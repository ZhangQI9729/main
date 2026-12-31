import Kawasaki.Marks

/-! The signed compensation identity and adaptedness for predictable
marked integrands, including random integrable envelopes. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem.Chain
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {a u b : ℝ} {F : Marked Ω I}
    (h : Chain ℓ μ X) (label : S → S → I)
    (hf : PredictableMark h.past a F) (he : MarkEnvelope μ u b F) (hau : a ≤ u)
include hf he hau

omit [Fintype I] in
theorem component_integrable (w : Ω) (i : I) :
    IntegrableOn (fun t => J.intensity label (X t w) i * F t w i) (Set.Ioc u b) :=
  ((he i).interval (hf i) hau w).bdd_mul (h.time_measurable w (J.diagonal
    (tag label i))).aestronglyMeasurable (c := ‖J.diagonal (tag label i)‖)
      (Eventually.of_forall fun t => norm_le_pi_norm (J.diagonal (tag label i)) (X t w))

theorem charge_integrable (w : Ω) :
    IntegrableOn (fun t => J.charge label (X t w) (F t w)) (Set.Ioc u b) :=
  integrable_finset_sum _ fun i _ => h.component_integrable label hf he hau w i

theorem compensating_eq (w : Ω) :
    J.compensating X label F u b w =
    ∑ i, scalarCost J X (tag label i) (fun t v => F t v i) u b w :=
  integral_finset_sum _ fun i _ => h.component_integrable label hf he hau w i

variable [Nonempty S] [IsProbabilityMeasure μ] (hr : ℓ.Runs u) (hub : u ≤ b)
include hr hub

theorem mark_adapted :
    Measurable[h.past b] (h.jumping label F u b) ∧
    Measurable[h.past b] (J.compensating X label F u b) := by
  have hm (i : I) := h.scalar_adapted (tag_nonneg label i) (tag_self _ _) (hf i) hau hr hub
  rw [funext (h.jumping_eq label F),funext (h.compensating_eq label hf he hau)]
  exact ⟨Finset.measurable_fun_sum _ (fun i _ => (hm i).1),
    Finset.measurable_fun_sum _ (fun i _ => (hm i).2)⟩

theorem mark_compensation :
    Integrable (h.jumping label F u b) μ ∧ Integrable (J.compensating X label F u b) μ ∧
    (∫ w, h.jumping label F u b w ∂μ) = ∫ w, J.compensating X label F u b w ∂μ := by
  have hm (i : I) := h.scalar_compensation (tag_nonneg label i) (tag_self _ _) (hf i) hau hr hub (he i)
  rw [funext (h.jumping_eq label F),funext (h.compensating_eq label hf he hau)]
  refine ⟨integrable_finset_sum _ (fun i _ => (hm i).1),
    integrable_finset_sum _ (fun i _ => (hm i).2.1),?_⟩
  rw [integral_finset_sum _ (fun i _ => (hm i).1),
    integral_finset_sum _ (fun i _ => (hm i).2.1)]
  exact sum_congr rfl fun i _ => (hm i).2.2

theorem compensated_zero :
    Integrable (h.compensated label F u b) μ ∧ (∫ w, h.compensated label F u b w ∂μ) = 0 := by
  obtain ⟨hi,hj,heq⟩ := h.mark_compensation label hf he hau hr hub
  exact ⟨hi.sub hj,by unfold compensated; rw [integral_sub hi hj,heq,sub_self]⟩

end Kawasaki.JumpSystem.Chain

