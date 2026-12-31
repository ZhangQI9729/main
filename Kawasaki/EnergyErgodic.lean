import Kawasaki.EnergyOrigin

/-! Invariant events are trivial whenever the sampled transition has
a unique invariant law. No mixing assumption on the process is used. -/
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

theorem indicator_norm {α : Type} (A : Set α) (x : α) : ‖A.indicator (1 : α → ℝ) x‖ ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

theorem cylinder_observable (hB : B₀ ∈ measurableCylinders (fun _ : ℝ≥0 => Phase)) :
    ∃ T : ℝ, 0 ≤ T ∧ ∃ g, Observable T (B₀.indicator 1) g 1 := by
  obtain ⟨J,B,hB',he⟩ := (mem_measurableCylinders _).mp hB
  obtain ⟨r,hr⟩ := J.exists_le
  let τ (t : J) : Window r := ⟨t.val,t.val.property,hr _ t.property⟩
  let readTimes (q : Trajectory r) (t : J) := q (τ t)
  have hm : Measurable readTimes := measurable_pi_lambda _ fun t => (continuous_eval_const _).measurable
  refine ⟨r,r.property,(readTimes ⁻¹' B).indicator 1,measurable_one.indicator (cylinder_meas hB),
    measurable_one.indicator (hm hB'),indicator_norm _,indicator_norm _,fun p q hp => ?_⟩
  have hx : J.restrict p = readTimes q := funext fun t => hp (τ t)
  have hy : p ∈ B₀ ↔ q ∈ readTimes ⁻¹' B := by
    rw [he]
    change J.restrict p ∈ B ↔ readTimes q ∈ B
    rw [hx]
  by_cases ha : p ∈ B₀
  · rw [indicator_of_mem ha,indicator_of_mem (hy.mp ha)]; rfl
  rw [indicator_of_notMem ha,indicator_of_notMem (mt hy.mpr ha)]

theorem restricted_law (h : F.Realizes P 𝓕 X)
    (hm : ∀ t, 0 ≤ t → Measurable[𝓕 t] (X t)) (hr : ReversibleLaw P X)
    (hδ : 0 < δ) (hS : MeasurableSet S) (hi : advance δ ⁻¹' S = S)
    (hu : UniqueFinite (F.kernel δ) (P.map (X 0))) :
    (P.map (timeline X)).restrict S = P.map (timeline X) S • P.map (timeline X) := by
  let R := P.map (timeline X)
  haveI : IsFiniteMeasure (R S • R) := R.smul_finite (measure_ne_top _ _)
  have he (B) (hb : B ∈ measurableCylinders (fun _ : ℝ≥0 => Phase)) :
      R.restrict S B = (R S • R) B := by
    obtain ⟨T,hT,g,hg⟩ := cylinder_observable hb
    have hl := (h T hT).origin_mean hm hr hδ hS hi hg
    have hk := (h T hT).origin_mean hm hr hδ MeasurableSet.univ preimage_univ hg
    rw [origin_unique h hm hr hδ hS hi hu,integral_smul_measure,← hk,setIntegral_univ,
      ← integral_smul_measure] at hl
    rw [integral_indicator_one (cylinder_meas hb),integral_indicator_one (cylinder_meas hb)] at hl
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hl
  apply pi_law_ext
  intro J
  ext B hb
  rw [Measure.map_apply (Finset.measurable_restrict _) hb,
    Measure.map_apply (Finset.measurable_restrict _) hb]
  exact he _ ((mem_measurableCylinders _).mpr ⟨J,B,hb,rfl⟩)

theorem ergodic (h : F.Realizes P 𝓕 X)
    (hm : ∀ t, 0 ≤ t → Measurable[𝓕 t] (X t)) (hr : ReversibleLaw P X)
    (hδ : 0 < δ) (hu : UniqueFinite (F.kernel δ) (P.map (X 0))) :
    Ergodic (advance δ) (P.map (timeline X)) := by
  let R := P.map (timeline X)
  haveI : IsProbabilityMeasure R := Measure.isProbabilityMeasure_map (timeline_meas hr).aemeasurable
  refine ⟨advance_preserving hr δ,⟨?_⟩⟩
  intro A hA hi
  rw [eventuallyConst_set]
  by_cases hz : R A = 0
  · right
    rw [ae_iff]; simpa only [not_not,Set.setOf_mem_eq] using hz
  have he : R A * R A = R A := by
    have ha : R.restrict A = R A • R := restricted_law h hm hr hδ hA hi hu
    exact (congrArg (fun m : Measure Timeline => m A) ha.symm).trans
      (by rw [Measure.restrict_apply hA,inter_self])
  have ha := (ENNReal.mul_right_inj hz (measure_ne_top _ _)).mp (he.trans (mul_one _).symm)
  left
  rw [ae_iff]
  change R Aᶜ = 0
  rw [measure_compl hA (measure_ne_top _ _),measure_univ,ha,tsub_self]

end Kawasaki.Energy

