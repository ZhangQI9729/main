import Kawasaki.SpinEntropy
import Kawasaki.EntropyEstimates

/-! The supremum of the integrated drift is an event on the future spin trajectory, including time T. -/
open MeasureTheory InformationTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω Λ : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ ℓ' : J.Schedule} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ η : Measure Ω} {ν : Measure Λ} {X : ℝ → Ω → S} {Y : ℝ → Λ → S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {π : ProbabilityMeasure S} {T : ℝ}

def StepSample.peakEvent (f : S → ℝ) (T δ : ℝ) :=
  ⋃ t ∈ watch 0 T, {v : StepSample S | δ < |∫ r in (0:ℝ)..t, f (v.val r)|}

omit [Nonempty S] in
theorem StepSample.meas_peakEvent (f : S → ℝ) (T δ : ℝ) :
    MeasurableSet (peakEvent f T δ) := by
  apply MeasurableSet.biUnion (watch_countable _ _)
  intro t _
  have hm : Measurable (fun v : StepSample S => ∫ r in (0:ℝ)..t, f (v.val r)) := by
    have he := (joint f).stronglyMeasurable
    unfold intervalIntegral
    exact (he.integral_prod_right'.sub he.integral_prod_right').measurable
  exact measurableSet_lt measurable_const hm.abs

omit [Nonempty S] [IsProbabilityMeasure μ] [MeasurableSingletonClass S] [MeasurableSpace S] in
theorem Chain.future_occupation (h : Chain ℓ μ X) (ht : 0 ≤ T) (f : S → ℝ) (δ : ℝ) :
    h.futureSample ⁻¹' StepSample.peakEvent f T δ =
      {w | δ < peak (occupation X f 0) 0 T w} := by
  ext w
  have hr := h.occupation_regular f 0 T
  have he (t : ℝ) (ht' : t ∈ watch 0 T) :
      (∫ r in (0:ℝ)..t, f ((h.futureSample w).val r)) = occupation X f 0 t w :=
    congrFun (forward_occupation X f (watch_sub ht ht').1) w
  simp only [mem_preimage,StepSample.peakEvent,mem_iUnion,mem_setOf_eq]
  constructor
  · rintro ⟨t,ht',hl⟩
    rw [he _ ht'] at hl
    exact hl.trans_le (hr.le_peak (watch_sub ht ht') w)
  intro hl
  by_contra! hn
  refine hl.not_ge (hr.from_watch ht fun t ht' => ?_)
  rw [← he _ ht']
  exact hn _ ht'

omit [Nonempty S] [IsProbabilityMeasure μ] in
theorem Chain.future_peak (h : Chain ℓ μ X) (ht : 0 ≤ T) (f : S → ℝ) (δ : ℝ)
    (P : Measure Ω) :
    P.real {w | δ < peak (occupation X f 0) 0 T w} =
      (P.map h.futureSample).real (StepSample.peakEvent f T δ) := by
  rw [measureReal_def,measureReal_def,Measure.map_apply h.futureSample_meas
    (StepSample.meas_peakEvent _ _ _),h.future_occupation ht]

omit [Nonempty S] [IsProbabilityMeasure μ] [MeasurableSingletonClass S]
    [MeasurableSpace S] in
theorem Chain.bracket_error (h : Chain ℓ μ X) (ht : 0 ≤ T) (f g : S → ℝ) (c δ : ℝ) :
    discrepancy T δ (J.compensator X f g 0) (fun t _ => t*c) =
      {w | δ < peak (occupation X (fun x => J.bracket f g x - c) 0) 0 T w} := by
  let u (x : S) := J.bracket f g x - c
  have hr := h.occupation_regular u 0 T
  ext w
  have he (t : ℝ) (ht' : t ∈ Icc 0 T) :
      dist (J.compensator X f g 0 t w) (t*c) = |occupation X u 0 t w| := by
    simp only [Real.dist_eq,compensator,max_eq_right ht'.1,occupation,u]
    rw [intervalIntegral.integral_sub (h.time_integrable _ _ _ w)
      (intervalIntegrable_const),intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  change (∃ t ∈ Icc 0 T, δ < dist _ _) ↔ δ < peak (occupation X u 0) 0 T w
  constructor
  · rintro ⟨t,ht',hl⟩
    rw [he _ ht'] at hl
    exact hl.trans_le (hr.le_peak ht' w)
  intro hl
  by_contra! hn
  exact hl.not_ge (peak_le ht fun t ht' => (he t ht').symm.le.trans (hn _ ht'))

end Kawasaki.JumpSystem

