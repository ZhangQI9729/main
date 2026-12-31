import Kawasaki.JumpForm

/-! The polynomial identity at a finite starting time and at the negative infinite starting point. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F G : Marked Ω I}
    {a b t T C : ℝ} {w : Ω}
namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)

omit [Fintype I] in
theorem sum_square_pos (hs : h.sumsAt label (jumpPower F 2) T w) (ht : t ≤ T) :
    0 ≤ h.sumFromPast label (jumpPower F 2) t w :=
  ge_of_tendsto' (h.sum_pieces label hs ht).1 (fun _ => sum_nonneg fun _ _ => sq_nonneg _)

omit [Fintype I] in
theorem sum_square_le (hs : h.sumsAt label (jumpPower F 2) T w)
    (ha : a ≤ t) (ht : t ≤ T) :
    h.sumFromPast label (jumpPower F 2) a w ≤ h.sumFromPast label (jumpPower F 2) t w := by
  rw [h.sum_increment label hs ha ht]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

variable [IsProbabilityMeasure μ] [Nonempty S] (hc : 0 ≤ C) (hb : MarkBound F C)
include hc hb

theorem finite_form (hm : PredictableMark h.past a F) (hr : ℓ.Runs a)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3) (t : ℝ) (w : Ω) :
    h.iterated label F a j t w = jumpForm j (h.compensated label F a t w)
      (h.jumping label (jumpPower F 2) a t w) (h.jumping label (jumpPower F 3) a t w) := by
  rcases le_total a t with hat | hat
  · obtain ⟨h₂,h₃⟩ := h.finite_jump_hermite label hc hb hm hr hat w 0
    simp only [H_two,H_three,sub_zero,mul_zero,zero_mul] at h₂ h₃
    interval_cases j
    · rw [h.iterated_one,form_one]
    · rw [form_two]; linarith
    rw [form_three]; linarith
  rw [h.compensated_before label _ hat,h.jumping_before label _ hat w,
    h.jumping_before label _ hat w,Pi.zero_apply,form_zero hj hj']
  cases j
  · omega
  simp only [iterated,h.compensated_before label _ hat,Pi.zero_apply,mul_zero]

theorem past_form (hm : ∀ a, PredictableMark h.past a F) (hr : ∀ a, ℓ.Runs a)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 3)
    (hs : h.sumsAt label (jumpPower F 2) T w) (hu : h.sumsAt label (jumpPower F 3) T w)
    (ht : t ≤ T) {x : ℝ}
    (hx : Tendsto (fun a => h.compensated label F a t w) atBot (𝓝 x)) :
    h.iterFromPast label F j t w = jumpForm j x
      (h.sumFromPast label (jumpPower F 2) t w)
      (h.sumFromPast label (jumpPower F 3) t w) := by
  have hl := ((form_cont hj').tendsto _).comp (hx.prodMk_nhds
    ((h.sum_pieces label hs ht).1.prodMk_nhds (h.sum_pieces label hu ht).1))
  exact Tendsto.limUnder_eq (hl.congr fun a =>
    (h.finite_form label hc hb (hm a) (hr a) hj hj' t w).symm)

end Kawasaki.JumpSystem.Chain

