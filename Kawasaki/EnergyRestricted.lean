import Kawasaki.EnergyObservable

/-! The future distribution given the initial position is unchanged by
restriction to a shift-invariant event. -/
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
variable {f : Timeline → ℝ} {g : Trajectory T → ℝ}
  [IsProbabilityMeasure P]

theorem RestartLaw.restricted (h : RestartLaw P 𝓕 X E)
    (hm : ∀ t, 0 ≤ t → Measurable[𝓕 t] (X t)) (hr : ReversibleLaw P X)
    (hδ : 0 < δ) (hS : MeasurableSet S) (hi : advance δ ⁻¹' S = S)
    (ho : Observable T f g K) :
    (∫ x in S, f x ∂P.map (timeline X)) =
      ∫ x in S, E.value g (x 0) ∂P.map (timeline X) := by
  let v (x : Timeline) := E.value g (x 0)
  have hv : Measurable v := (E.value_meas ho.mg).comp (measurable_pi_apply _)
  have hb (x) : ‖v x‖ ≤ K := E.value_bound ho.bg _
  have hin {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
      {a : α → ℝ} (ha : Measurable a) (hb : ∀ x, ‖a x‖ ≤ K) : Integrable a μ :=
    Integrable.of_bound ha.aestronglyMeasurable K (ae_of_all _ hb)
  change (∫ x in S, f x ∂P.map (timeline X)) = ∫ x in S, v x ∂P.map (timeline X)
  rw [← sub_eq_zero,← integral_sub (hin ho.mf ho.bf) (hin hv hb)]
  apply invariant_orthogonal hδ hS hi (advance_preserving hr) (ho.mf.sub hv)
    (fun x => (norm_sub_le _ _).trans (add_le_add (ho.bf x) (hb x)))
  intro B hB
  obtain ⟨r,hpast⟩ := future_past hm hB
  refine ⟨r,fun u hu => ?_⟩
  have hu' := advance_meas u
  erw [setIntegral_map (cylinder_meas hB) ((ho.mf.sub hv).comp hu').aestronglyMeasurable
    (timeline_meas hr).aemeasurable]
  simp only [Function.comp_apply]
  have hh := hu'.comp (timeline_meas hr)
  erw [integral_sub (hin (ho.mf.comp hh) (fun _ => ho.bf _))
    (hin (hv.comp hh) (fun _ => hb _))]
  apply sub_eq_zero.mpr
  have hv' (w) : v (advance u (timeline X w)) = E.value g (X u w) := by
    simp [v,advance,timeline]
  simp_rw [Function.comp_apply,hv']
  exact h.observation (hm _ u.property) ho (hpast u hu)

def origin (R : Measure Timeline) (S : Set Timeline) : Measure Phase :=
  (R.restrict S).map (fun x => x 0)

instance [IsFiniteMeasure R] : IsFiniteMeasure (origin R S) :=
  Measure.isFiniteMeasure_map _ _

theorem RestartLaw.origin_mean (h : RestartLaw P 𝓕 X E)
    (hm : ∀ t, 0 ≤ t → Measurable[𝓕 t] (X t)) (hr : ReversibleLaw P X)
    (hδ : 0 < δ) (hS : MeasurableSet S) (hi : advance δ ⁻¹' S = S)
    (ho : Observable T f g K) :
    (∫ x in S, f x ∂P.map (timeline X)) =
      ∫ x, E.value g x ∂origin (P.map (timeline X)) S := by
  rw [origin,integral_map (measurable_pi_apply 0).aemeasurable (E.value_meas ho.mg).aestronglyMeasurable]
  exact h.restricted hm hr hδ hS hi ho

end Kawasaki.Energy

