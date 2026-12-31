import Kawasaki.JumpHermite

/-! Changing the optional quadratic variation to a deterministic variance in degrees two and three. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F G : Marked Ω I}
    {a b t C : ℝ}
namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)

theorem power_sum (F : Marked Ω I) (a b : ℝ) (w : Ω) (k : ℕ) :
    h.jumping label (jumpPower F k) a b w =
      (h.regular w).jumpSum a b (fun t =>
        (h.compensated label F a t w - h.leftComp label F a t w)^k) := by
  refine sum_congr rfl fun t ht => ?_
  have hm := (h.regular w).mem_jumps.mp ht
  simp only [h.comp_jump,if_pos ((h.regular w).mem_jumps.mpr ⟨⟨hm.1.1,le_rfl⟩,hm.2⟩)]
  rfl

theorem cubic_le_square (hb : MarkBound F C) (a b : ℝ) (w : Ω) :
    (h.regular w).jumpSum a b (fun t =>
        |h.compensated label F a t w - h.leftComp label F a t w|^3) ≤
      C * h.jumping label (jumpPower F 2) a b w := by
  rw [h.power_sum,StepPath.jumpSum,StepPath.jumpSum,mul_sum]
  refine sum_le_sum fun t ht => ?_
  have hm := (h.regular w).mem_jumps.mp ht
  simp only [h.comp_jump,if_pos ((h.regular w).mem_jumps.mpr ⟨⟨hm.1.1,le_rfl⟩,hm.2⟩)]
  rw [pow_succ',sq_abs]
  exact mul_le_mul_of_nonneg_right (hb _ _ _) (sq_nonneg _)

variable [IsProbabilityMeasure μ] [Nonempty S]

theorem finite_jump_hermite (hc : 0 ≤ C) (hb : MarkBound F C)
    (hf : PredictableMark h.past a F) (hr : ℓ.Runs a) (hab : a ≤ b) (w : Ω) (V : ℝ) :
    let M := h.compensated label F a b w
    let E := h.jumping label (jumpPower F 2) a b w - V
    H 2 M V - h.iterated label F a 2 b w = E ∧
      H 3 M V - h.iterated label F a 3 b w =
        3*M*E - 2*h.jumping label (jumpPower F 3) a b w := by
  intro M E
  rw [← h.jump_square label hf hb.envelope hab w,← h.jump_cube label hc hb hf hr hab w]
  simp only [M,E,H_two,H_three]
  constructor <;> ring

end Kawasaki.JumpSystem.Chain

