import Kawasaki.FrozenMarkov

/-! Integrability and stationary cancellation for an arbitrary
continuous test of the joint state. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    {p : S → ℝ} {hsym : J.Symmetric p} {hp : ∀ x, 0 ≤ p x} {h1 : ∑ x, p x = 1}
    {a s t : ℝ}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [MeasurableSpace S] 
    {Y : ℝ → Ω → ι → ℝ} {V : S → (ι → ℝ) → ι → ℝ}
    {g : Chain (JumpSystem.stationary hsym hp h1) μ X}
namespace Driven
variable [MeasurableSingletonClass S] [IsProbabilityMeasure μ] (h : Driven g Y V)
    {F : (ι → ℝ) → S → ℝ}

def quotient (J : JumpSystem S B) (F : (ι → ℝ) → S → ℝ) (X : ℝ → Ω → S)
    (Y : ℝ → Ω → ι → ℝ) (t : ℝ) (w : Ω) :=
  (F (Y t w) (X t w)-F (Y 0 w) (X t w) +
    (J.P t (F (Y 0 w)) (X 0 w)-F (Y 0 w) (X 0 w)))/t

omit [IsProbabilityMeasure μ] in
theorem test_meas (hf : Continuous F) : Measurable (fun z : S × (ι → ℝ) => F z.2 z.1) :=
  measurable_from_prod_countable_right fun i => ((continuous_apply i).comp hf).measurable

include h

omit [MeasurableSingletonClass S] [IsProbabilityMeasure μ] in
theorem test_bound (hf : Continuous F) : ∃ A, ∀ t w, ‖F (Y t w)‖ ≤ A := by
  obtain ⟨C,_,hb⟩ := h.bounded
  obtain ⟨A,ha⟩ := (isCompact_closedBall (0 : ι → ℝ) C).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨A,fun t w => ha _ (by rw [Metric.mem_closedBall,dist_zero_right]; exact hb t w)⟩

theorem test_int (hf : Continuous F) (s t : ℝ) :
    Integrable (fun w => F (Y s w) (X t w)) μ := by
  obtain ⟨A,ha⟩ := h.test_bound hf
  exact Integrable.of_bound ((test_meas hf).comp
      ((g.measurable t).prodMk (h.measurable s))).aestronglyMeasurable A
    (ae_of_all _ fun w => (norm_le_pi_norm _ _).trans (ha s w))

theorem quotient_int (hf : Continuous F) (t : ℝ) :
    Integrable (quotient J F X Y t) μ :=
  (((h.test_int hf t t).sub (h.test_int hf 0 t)).add
    ((h.test_int ((J.P t).continuous.comp hf) 0 0).sub (h.test_int hf 0 0))).div_const _

theorem cancel (hf : Continuous F) (ht : 0 ≤ t) :
    (∫ w, quotient J F X Y t w ∂μ) = 0 := by
  obtain ⟨A,ha⟩ := h.test_bound hf
  have he := g.frozen ht (hf.measurable.comp (h.adapted 0)) (ha 0)
  have hu := congrArg (fun q : Measure (S × (ι → ℝ)) => ∫ z, F z.2 z.1 ∂q) (h.stationary t)
  simp only [Function.comp_apply,sub_zero] at he
  dsimp only at hu
  rw [integral_map (h.pair t).aemeasurable (test_meas hf).aestronglyMeasurable,
    integral_map (h.pair 0).aemeasurable (test_meas hf).aestronglyMeasurable] at hu
  have hi := h.test_int ((J.P t).continuous.comp hf) 0 0
  unfold quotient
  erw [integral_div,integral_add ((h.test_int hf t t).sub (h.test_int hf 0 t))
    (hi.sub (h.test_int hf 0 0)),integral_sub (h.test_int hf t t) (h.test_int hf 0 t),
    integral_sub hi (h.test_int hf 0 0),hu,he]
  simp only [Function.comp_apply]
  ring

end Driven
end Kawasaki.JumpSystem
