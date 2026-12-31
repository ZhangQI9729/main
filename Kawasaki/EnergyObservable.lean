import Kawasaki.EnergyEvents

/-! Conditional distribution of any finite-window observable under a time shift. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {σ : ℝ} {Q : Measure (Noise T)} {B : RealMode → ℝ → W → ℝ}
  {x y z : Phase} {w u : Noise T} {L : ℝ}
open scoped BoundedContinuousFunction
variable {X : ℝ → W → Phase} {E : Evolution H M D ν A χ σ T}
  {μ : Measure Phase} {Φ : ProbabilityMeasure Spectrum}
open scoped symmDiff
variable {R : Measure Timeline} {δ r u : ℝ≥0} {J : Finset ℝ≥0}
  {F : Family H M D ν A χ σ} {S B₀ : Set Timeline}

structure Observable (T : ℝ) (f : Timeline → ℝ) (g : Trajectory T → ℝ) (K : ℝ) : Prop where
  mf : Measurable f
  mg : Measurable g
  bf : ∀ p, ‖f p‖ ≤ K
  bg : ∀ p, ‖g p‖ ≤ K
  agree : ∀ (p : Timeline) (q : Trajectory T), (∀ t : Window T, p ⟨t,t.property.1⟩ = q t) → f p = g q

def Evolution.value (E : Evolution H M D ν A χ σ T) (g : Trajectory T → ℝ) (x : Phase) :=
  ∫ w, g (E.run x w) ∂E.Q

variable {f : Timeline → ℝ} {g : Trajectory T → ℝ}

theorem Evolution.value_meas (E : Evolution H M D ν A χ σ T) (hg : Measurable g) :
    Measurable (E.value g) :=
  (hg.comp (E.G.flow_meas E.N)).stronglyMeasurable.integral_prod_right'.measurable

theorem Evolution.value_bound (E : Evolution H M D ν A χ σ T) (hg : ∀ p, ‖g p‖ ≤ K) (x : Phase) :
    ‖E.value g x‖ ≤ K := by
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := E.Q)
    (f := fun w => g (E.run x w)) (ae_of_all _ fun _ => hg _)

variable [IsProbabilityMeasure P]

theorem RestartLaw.observation (h : RestartLaw P 𝓕 X E) (hu : Measurable[𝓕 u] (X u))
    (ho : Observable T f g K) {A : Set W} (ha : MeasurableSet[𝓕 u] A) :
    (∫ w in A, f (advance u (timeline X w)) ∂P) = ∫ w in A, E.value g (X u w) ∂P := by
  obtain ⟨B,hb,hl,hi,he⟩ := h u u.property
  have hz : Measurable[𝓕 u] (A.indicator (1 : W → ℝ)) := by
    letI : MeasurableSpace W := 𝓕 u
    exact measurable_one.indicator ha
  have hz' (w) : ‖A.indicator (1 : W → ℝ) w‖ ≤ 1 := by
    by_cases hw : w ∈ A <;> simp [hw]
  have hh := innovation_average (hz.mono (𝓕.le _) le_rfl) (hu.mono (𝓕.le _) le_rfl) hb hl
    (hi _ _ (hz.prodMk hu)) (ho.mg.comp (E.G.flow_meas E.N)) hz' (fun _ => ho.bg _)
  have ha' := 𝓕.le u A ha
  rw [← integral_indicator ha',← integral_indicator ha']
  refine Eq.trans (integral_congr_ae ?_) (hh.trans (integral_congr_ae ?_))
  · filter_upwards [he] with w hw
    have hx := ho.agree (advance u (timeline X w)) (E.run (X u w) (B w)) (fun t => (hw t).symm)
    by_cases hw' : w ∈ A
    · rw [indicator_of_mem hw',indicator_of_mem hw',Pi.one_apply,one_mul]
      exact hx
    rw [indicator_of_notMem hw',indicator_of_notMem hw',zero_mul]
  apply ae_of_all
  intro w
  dsimp only
  by_cases hw' : w ∈ A
  · rw [indicator_of_mem hw',indicator_of_mem hw',Pi.one_apply,one_mul]; rfl
  rw [indicator_of_notMem hw',indicator_of_notMem hw',zero_mul]

end Kawasaki.Energy

