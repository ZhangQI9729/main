import Kawasaki.MarkIncrement

/-! The compensated integral is a martingale. No time regularity is
assumed of the integrand beyond predictability. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {a u b : ℝ} {F : Marked Ω I}

def LocalEnvelope (μ : Measure Ω) (a : ℝ) (F : Marked Ω I) :=
  ∀ b, a ≤ b → MarkEnvelope μ a b F

omit [Fintype I] in
theorem MarkBound.localEnvelope [IsFiniteMeasure μ] {C : ℝ} (hf : MarkBound F C) :
    LocalEnvelope μ a F := fun _ _ => hf.envelope

namespace Chain
variable [Nonempty S] [IsProbabilityMeasure μ] (h : Chain ℓ μ X) (label : S → S → I)
    (hf : PredictableMark h.past a F) (he : LocalEnvelope μ a F) (hr : ℓ.Runs a)
include hf he hr

theorem compensating_adapted : StronglyAdapted h.past (J.compensating X label F a) := by
  intro b
  rcases le_total a b with hb|hb
  · exact (h.mark_adapted label hf (he b hb) le_rfl hr hb).2.stronglyMeasurable
  rw [funext (compensating_before J X label F hb)]
  exact stronglyMeasurable_const

theorem compensated_adapted : StronglyAdapted h.past (h.compensated label F a) := by
  intro b
  rcases le_total a b with hb|hb
  · have hm := h.mark_adapted label hf (he b hb) le_rfl hr hb
    exact (hm.1.sub hm.2).stronglyMeasurable
  rw [h.compensated_before label F hb]
  exact stronglyMeasurable_const

theorem compensated_int (t : ℝ) : Integrable (h.compensated label F a t) μ := by
  rcases le_total a t with ht|ht
  · exact (h.compensated_zero label hf (he t ht) le_rfl hr ht).1
  rw [h.compensated_before label F ht]
  exact integrable_zero _ _ μ

theorem compensated_set (hub : u ≤ b) {A : Set Ω} (ha : MeasurableSet[h.past u] A) :
    (∫ w in A, h.compensated label F a u w ∂μ) = ∫ w in A, h.compensated label F a b w ∂μ := by
  rcases le_total a u with hau|hua
  · have hz := h.compensated_centered label hf ((he b (hau.trans hub)).restrict hau)
      (hr.later hau) hau hub ha
    simp_rw [← h.compensated_sub label hf (he b (hau.trans hub)) hau hub] at hz
    rw [integral_sub (h.compensated_int label hf he hr _).integrableOn
      (h.compensated_int label hf he hr _).integrableOn] at hz
    exact (sub_eq_zero.mp hz).symm
  rw [h.compensated_before label F hua]
  rcases le_total a b with hb|hb
  · rw [h.compensated_centered label hf (he b hb) hr le_rfl hb (h.past.mono hua _ ha)]
    simp
  rw [h.compensated_before label F hb]

theorem compensated_martingale : Martingale (h.compensated label F a) h.past μ := by
  refine ⟨h.compensated_adapted label hf he hr,fun s t hst => ?_⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq (h.past.le s)
    (h.compensated_int label hf he hr t)
    (fun _ _ _ => (h.compensated_int label hf he hr s).integrableOn)
    (fun _ ha _ => h.compensated_set label hf he hr hst ha)
    ((h.compensated_adapted label hf he hr) s).aestronglyMeasurable).symm

end Chain
end Kawasaki.JumpSystem

