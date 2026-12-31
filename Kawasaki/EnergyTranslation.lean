import Kawasaki.EnergyFourth

/-! Spatial differencing with the positive mixed square retained. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {N : ℕ} {f g v w z : Grid N → ℂ} {B P U G L E : ℝ}

theorem cross_shift (w : Grid N → ℂ) (y : Grid N) :
    second (gridShift y w * w) ≤ second (w*w) := by
  apply le_of_sq_le_sq _ (second_pos _)
  rw [second_sq,second_sq]
  have e := gridL2_shift (w*w) y
  have h : 2*gridL2Sq (gridShift y w*w) ≤ gridL2Sq (gridShift y (w*w)) + gridL2Sq (w*w) := by
    unfold gridL2Sq
    rw [← mul_add,mul_left_comm,← sum_add_distrib,mul_sum]
    apply mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (sq_nonneg _)
    simp only [gridShift,Pi.mul_apply,norm_mul]
    nlinarith [sq_nonneg (‖w (x+y)‖^2-‖w x‖^2)]
  linarith

theorem shift_second (f : Grid N → ℂ) (y : Grid N) :
    second (gridShift y f-f) ≤ 2*‖gridPoint y‖ * first f := by
  simpa only [rpow_one] using gridShift_L2 zero_lt_one le_rfl y f

theorem shift_third (v w : Grid N → ℂ) (y : Grid N) :
    gridL1 (gridShift y (v*w*w) - v*w*w) ≤
      ‖gridPoint y‖ * (4*second (v*w)*first w + 2*(first v * second (w*w))) := by
  have he : gridShift y (v*w*w) - v*w*w =
      gridShift y (v*w)*(gridShift y w-w) + (v*w)*(gridShift y w-w) +
      (gridShift y v-v)*(gridShift y w*w) := by
    funext x
    simp only [gridShift,Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
    ring
  rw [he]
  apply (gridL1_add _ _).trans
  apply (add_le_add ((gridL1_add _ _).trans
    (add_le_add (gridL1_mul _ _) (gridL1_mul _ _))) (gridL1_mul _ _)).trans
  rw [gridL2_shift]
  have hw := shift_second w y
  have ht := first_pos v
  apply (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hw (second_pos (v*w)))
    (mul_le_mul_of_nonneg_left hw (second_pos (v*w))))
    (mul_le_mul (shift_second v y) (cross_shift w y) (second_pos _) (by positivity))).trans_eq
  ring

theorem shift_easy (f : Grid N → ℂ) (y : Grid N) :
    gridL1 (gridShift y f - f) ≤ 2*gridL1 f := by
  rw [sub_eq_add_neg]
  apply (gridL1_add _ _).trans_eq
  rw [gridL1_shift,two_mul]
  simp [gridL1]

theorem quarter_bound {F R : ℝ} (hF : 0 ≤ F) (hB : 0 ≤ B)
    (hf : 2*gridL1 f ≤ F)
    (hs : ∀ y, gridL1 (gridShift y f - f) ≤ ‖gridPoint y‖ * R)
    (hE : F^3 * R ≤ B^4) : gridModulus (1/4) f ≤ B := by
  apply gridModulus_le _ hB
  intro y _
  let x := gridL1 (gridShift y f - f)
  have hx : 0 ≤ x := gridL1_nonneg _
  have hu : x ≤ F := (shift_easy f y).trans hf
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,← rpow_mul_natCast (norm_nonneg _),show (1:ℝ)/4*(4:ℕ) = 1 by norm_num,rpow_one]
  change x^4 ≤ _
  calc
    _ = x^3*x := by ring
    _ ≤ F^3*(‖gridPoint y‖*R) := mul_le_mul (pow_le_pow_left₀ hx hu 3) (hs y) hx (by positivity)
    _ = ‖gridPoint y‖*(F^3*R) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (norm_nonneg _)

end Kawasaki.Energy

