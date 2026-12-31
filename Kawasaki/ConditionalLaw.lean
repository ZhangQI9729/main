import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! A fixed increment law on every restriction by a past event. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Kawasaki
variable {W E : Type} {𝓖 : MeasurableSpace W} [m : MeasurableSpace W] [e : MeasurableSpace E]
    {P : Measure W} [IsProbabilityMeasure P]
    {X : W → E} {μ : Measure E}

structure ConditionalLaw (P : Measure W) (𝓗 : MeasurableSpace W)
    (X : W → E) (μ : Measure E) : Prop where
  meas : Measurable[m] X
  restrict : ∀ A, MeasurableSet[𝓗] A → @Measure.map W E m e X (@Measure.restrict W m P A) = P A • μ

namespace ConditionalLaw
variable (h : ConditionalLaw P 𝓖 X μ)
include h

theorem law : P.map X = μ := by
  simpa only [Measure.restrict_univ,measure_univ,one_smul] using h.restrict univ .univ

omit [IsProbabilityMeasure P] in
theorem event {A : Set W} (ha : MeasurableSet[𝓖] A) {B : Set E} (hb : MeasurableSet B) :
    P (A ∩ X ⁻¹' B) = P A * μ B := by
  rw [inter_comm,← Measure.restrict_apply (h.meas hb),← Measure.map_apply h.meas hb,
      h.restrict A ha,Measure.smul_apply,smul_eq_mul]

theorem indep : Indep 𝓖 (MeasurableSpace.comap X e) P := by
  apply (Indep_iff _ _ _).2
  intro A C ha hc
  obtain ⟨B,hb,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hc
  rw [h.event ha hb,← Measure.map_apply h.meas hb,h.law]

omit [IsProbabilityMeasure P] in
theorem map {D : Type} [MeasurableSpace D] {f : E → D} (hf : Measurable f) :
    ConditionalLaw P 𝓖 (f ∘ X) (μ.map f) where
  meas := hf.comp h.meas
  restrict A ha := by rw [← Measure.map_map hf h.meas,h.restrict A ha,Measure.map_smul]

end ConditionalLaw
end Kawasaki
