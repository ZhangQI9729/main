import Kawasaki.SpinWindow

/-! l:entropy-transfer (i), including the exact density and the event estimate on D([0,T],S) for any realizations. -/
open MeasureTheory InformationTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω Λ : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ ℓ' : J.Schedule} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ η : Measure Ω} {ν : Measure Λ} {X : ℝ → Ω → S} {Y : ℝ → Λ → S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {π : ProbabilityMeasure S} {T : ℝ}
variable [MetricSpace S] [BorelSpace S]

def spinStart (S : Type) [MetricSpace S] (ht : 0 ≤ T) (x : DPath T S) : S :=
  x ⟨0,le_rfl,ht⟩

theorem Chain.spin_change (h : Chain ℓ μ X) (g : Chain ℓ' ν Y)
    (hr : ℓ.Runs 0) (hr' : ℓ'.Runs 0) (ht : 0 ≤ T)
    (ha : ν.map (Y 0) ≪ μ.map (X 0)) :
    InitialChange (μ.map (h.spinWindow T)) (ν.map (g.spinWindow T))
      (spinStart S ht) ⟨ν.map (Y 0),Measure.isProbabilityMeasure_map (g.measurable _).aemeasurable⟩ := by
  obtain ⟨η,hη,hc⟩ := initial_change
    (π := ⟨ν.map (Y 0),Measure.isProbabilityMeasure_map (g.measurable _).aemeasurable⟩)
    (h.measurable 0) ha
  have he : η.map (h.spinWindow T) = ν.map (g.spinWindow T) := by
    rw [h.spinWindow_eq,g.spinWindow_eq,
      ← Measure.map_map (StepSample.segment_meas ht) h.futureSample_meas,
      ← Measure.map_map (StepSample.segment_meas ht) g.futureSample_meas,
      h.futureSample_tilt g hr hr' hc rfl]
  rw [← he]
  exact hc.project (h.spinWindow_meas ht) (DPath.eval_measurable _) rfl

theorem Chain.spin_entropy (h : Chain ℓ μ X) (g : Chain ℓ' ν Y)
    (hr : ℓ.Runs 0) (hr' : ℓ'.Runs 0) (ht : 0 ≤ T)
    (hf : klDiv (ν.map (Y 0)) (μ.map (X 0)) ≠ ∞)
    {C : ℝ} (hb : (klDiv (ν.map (Y 0)) (μ.map (X 0))).toReal ≤ C) :
    let P := ν.map (g.spinWindow T)
    let Q := μ.map (h.spinWindow T)
    P.rnDeriv Q =ᵐ[Q] (ν.map (Y 0)).rnDeriv (μ.map (X 0)) ∘ spinStart S ht ∧
    klDiv P Q = klDiv (ν.map (Y 0)) (μ.map (X 0)) ∧
    ∀ E : Set (DPath T S), MeasurableSet E → 0 < Q.real E → Q.real E < 1 →
      P.real E ≤ (C + Real.log 2) / Real.log (1 / Q.real E) := by
  haveI := Measure.isProbabilityMeasure_map (μ := ν) (g.measurable 0).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (h.measurable 0).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) (g.spinWindow_meas ht).aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (h.spinWindow_meas ht).aemeasurable
  have hc := h.spin_change g hr hr' ht (klDiv_ne_top_iff.mp hf).1
  have he : (μ.map (h.spinWindow T)).map (spinStart S ht) = μ.map (X 0) :=
    Measure.map_map (DPath.eval_measurable _) (h.spinWindow_meas ht)
  have hd := hc.rn
  have hk := hc.entropy
  rw [he] at hd hk
  refine ⟨hd,hk,fun E hm hpos hlt => entropy_event ?_ ?_ hm hpos hlt⟩
  · rw [hk]; exact hf
  · rw [hk]; exact hb

end Kawasaki.JumpSystem

