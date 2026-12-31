import Kawasaki.EnergyRemainder
import Kawasaki.WindowRead

/-! A common deterministic subsequence of the smooth cutoffs supplies
the time estimates for the energy method, directly from WickOn. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : ℝ → Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}
  {φ : ℕ → ℕ}

def SquareControl (χ D T : ℝ) (φ : ℕ → ℕ) (x : ℝ → Rough H) :=
  ∃ K : ℝ, ∀ᶠ n in atTop, (∫ t, powerSize χ D (φ n) (x t)^8 ∂timeLaw T) ≤ K

def Vanish (χ D T : ℝ) (φ : ℕ → ℕ) (x v : ℝ → Rough H) :=
  Tendsto (fun n => ∫ t, residualSq χ D (φ n) (x t) (v t) ∂timeLaw T) atTop (𝓝 0)

structure Ready (M D χ T : ℝ) (φ : ℕ → ℕ) (x v : ℝ → Rough H) : Prop where
  cont : Continuous x
  mass : FixedMass x T M
  cube : MemLp v 8 (timeLaw T)
  real : ∀ᵐ r ∂timeLaw T, RealSpectrum (data (v r))
  sq : SquareControl χ D T φ x
  res : Vanish χ D T φ x v

theorem Ready.linear (hc : Continuous x) (hm : FixedMass x T M) :
    Ready M D 0 T φ x 0 := by
  refine ⟨hc,hm,?_,?_,?_,?_⟩
  · exact memLp_const (0 : Rough H)
  · refine ae_of_all _ fun _ => ?_
    have he : data (0 : Rough H) = 0 := by
      simpa using data_sub (0 : Rough H) 0
    simp [he,RealSpectrum]
  · exact ⟨0,by simp [powerSize]⟩
  · simp [Vanish,residualSq]

theorem Ready.extract (h : Ready M D χ T φ x v) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    Ready M D χ T (φ ∘ ψ) x v :=
  ⟨h.cont,h.mass,h.cube,h.real,h.sq.imp fun _ he => hψ.tendsto_atTop.eventually he,
    h.res.comp hψ.tendsto_atTop⟩

theorem Ready.congr (h : Ready M D χ T φ x v)
    (he : ∀ t ∈ Icc 0 T, y t = x t) (hy : Continuous y) (hf : f =ᵐ[timeLaw T] v) :
    Ready M D χ T φ y f := by
  refine ⟨hy,fun t ht => he t ht ▸ h.mass t ht,h.cube.ae_eq hf.symm,?_,?_,?_⟩
  · filter_upwards [hf,h.real] with t ht hr
    rw [ht]; exact hr
  · obtain ⟨K,hK⟩ := h.sq
    refine ⟨K,hK.mono fun j hj => le_trans (le_of_eq ?_) hj⟩
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [he t (Ioc_subset_Icc_self ht)]
  exact Tendsto.congr (fun j => integral_congr_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hf] with t ht hr
    rw [he t (Ioc_subset_Icc_self ht),hr])) h.res

variable {W : Type} [mW : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W}
    {F V : W × ℝ → Rough H}

local instance : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩

theorem slice_limit {L : Type} [NormedAddCommGroup L] {W' : Type}
    {U : ℕ → W' × ℝ → L} {V : W' × ℝ → L} {w : W'}
    (hu : ∀ j, MemLp (fun t => U j (w,t)) 8 (timeLaw T))
    (hv : MemLp (fun t => V (w,t)) 8 (timeLaw T))
    (he : Tendsto (fun j => asTimeLp (timeLaw T) 8 (U j) w) atTop
      (𝓝 (asTimeLp (timeLaw T) 8 V w))) :
    Tendsto (fun j => ∫ t, ‖U j (w,t)‖^8 ∂timeLaw T) atTop
        (𝓝 (∫ t, ‖V (w,t)‖^8 ∂timeLaw T)) ∧
      Tendsto (fun j => ∫ t, ‖U j (w,t)-V (w,t)‖^2 ∂timeLaw T) atTop (𝓝 0) := by
  apply eight_limit hu hv
  rw [asTimeLp_eq hv] at he
  refine he.congr fun j => ?_
  exact asTimeLp_eq (G := U j) (w := w) (hu j)

omit [IsProbabilityMeasure P] in
theorem extract_time (h : WickOn P Y D T m F) (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ w ∂P,
      Tendsto (fun j => ∫ t, ‖wickAt D m (φ (ψ j)) (trace Y w t)‖^8 ∂timeLaw T) atTop
        (𝓝 (∫ t, ‖F (w,t)‖^8 ∂timeLaw T)) ∧
      Tendsto (fun j => ∫ t, ‖wickAt D m (φ (ψ j)) (trace Y w t)-F (w,t)‖^2 ∂timeLaw T)
        atTop (𝓝 0) := by
  obtain ⟨ψ,hψ,he⟩ := (h.2.2.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [he,h.2.1] with w hw hv
  simp only [wickAt,lower_trace]
  have hi (j) : MemLp (fun t => wickField H (-1) roughOrder D m (φ (ψ j)) (Y.base (w,t)))
      8 (timeLaw T) := time_cont_lp
    ((wickField_cont _ _ _ _ _ _).comp (Y.state_cont zero_lt_one w)).continuousOn _
  exact slice_limit (U := fun j => wickField H (-1) roughOrder D m (φ (ψ j)) ∘ Y.base)
    (V := F) (w := w) hi hv hw

end Kawasaki.Energy

