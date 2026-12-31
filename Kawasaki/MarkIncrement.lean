import Kawasaki.MarkCompensation

/-! Conditional centering on past events and additivity. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {a u b : ℝ} {F : Marked Ω I}

def onEvent (u : ℝ) (A : Set Ω) (F : Marked Ω I) : Marked Ω I :=
  fun t w i => if u < t then A.indicator (fun z => F t z i) w else 0

theorem compensating_before (J : JumpSystem S B) (X : ℝ → Ω → S)
    (label : S → S → I) (F : Marked Ω I) (hbu : b ≤ u) (w : Ω) :
    J.compensating X label F u b w = 0 := by
  simp [compensating,Set.Ioc_eq_empty_of_le hbu]

namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)

omit [Fintype I] in
theorem jumping_before (F : Marked Ω I) (hbu : b ≤ u) (w : Ω) :
    h.jumping label F u b w = 0 := by
  apply sum_eq_zero
  intro t ht
  have hu := ((h.regular w).mem_jumps.mp ht).1
  exact (hu.1.not_ge (hu.2.trans hbu)).elim

theorem compensated_before (F : Marked Ω I) (hbu : b ≤ u) :
    h.compensated label F u b = 0 := by
  funext w
  rw [compensated,h.jumping_before label F hbu,compensating_before _ _ _ _ hbu,sub_zero]; rfl

theorem onEvent_eq (F : Marked Ω I) (u b : ℝ) (A : Set Ω) :
    h.compensated label (onEvent u A F) u b = A.indicator (h.compensated label F u b) := by
  funext w
  by_cases hw : w ∈ A
  · rw [Set.indicator_of_mem hw]
    apply congrArg₂ (· - ·)
    · apply sum_congr rfl
      intro t ht
      simp only [onEvent,if_pos ((h.regular w).mem_jumps.mp ht).1.1,Set.indicator_of_mem hw]
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      simp only [charge,onEvent,if_pos ht.1,Set.indicator_of_mem hw]
  rw [Set.indicator_of_notMem hw]
  simp [compensated,jumping,StepPath.jumpSum,compensating,charge,onEvent,hw]

variable (hf : PredictableMark h.past a F)
include hf

theorem compensating_add (he : MarkEnvelope μ a b F) (hau : a ≤ u) (hub : u ≤ b) (w : Ω) :
    J.compensating X label F a b w =
    J.compensating X label F a u w + J.compensating X label F u b w := by
  have hi := h.charge_integrable label hf he le_rfl w
  unfold compensating
  rw [← intervalIntegral.integral_of_le (hau.trans hub),← intervalIntegral.integral_of_le hau,
    ← intervalIntegral.integral_of_le hub]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hau).mpr (hi.mono_set (Set.Ioc_subset_Ioc_right hub)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hub).mpr (hi.mono_set (Set.Ioc_subset_Ioc_left hau)))).symm

theorem compensated_sub (he : MarkEnvelope μ a b F) (hau : a ≤ u) (hub : u ≤ b) (w : Ω) :
    h.compensated label F a b w - h.compensated label F a u w = h.compensated label F u b w := by
  unfold compensated jumping
  rw [(h.regular w).jumpSum_add hau hub,h.compensating_add label hf he hau hub]
  ring

theorem compensated_centered [Nonempty S] [IsProbabilityMeasure μ]
    (he : MarkEnvelope μ u b F) (hr : ℓ.Runs u) (hau : a ≤ u) (hub : u ≤ b)
    {A : Set Ω} (ha : MeasurableSet[h.past u] A) :
    (∫ w in A, h.compensated label F u b w ∂μ) = 0 := by
  have hf' : PredictableMark h.past a (onEvent u A F) := fun i => (hf i).tail_event hau ha
  have he' : MarkEnvelope μ u b (onEvent u A F) := fun i => (he i).tail_event A
  have hz := (h.compensated_zero label hf' he' hau hr hub).2
  rw [h.onEvent_eq,integral_indicator (h.past.le _ _ ha)] at hz
  exact hz

end Chain
end Kawasaki.JumpSystem

