import Kawasaki.SquareSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! A global Taylor remainder on the imaginary axis with a bounded
coefficient that tends to zero at the origin. -/
open Complex Finset
noncomputable section
namespace Kawasaki

def charWave (x : ℝ) := Complex.exp ((x:ℂ)*I)

theorem charWave_cont : Continuous charWave := by unfold charWave; fun_prop

@[simp] theorem charWave_zero : charWave 0 = 1 := by simp [charWave]
@[simp] theorem norm_charWave (x : ℝ) : ‖charWave x‖ = 1 := norm_exp_ofReal_mul_I _

theorem charWave_add (x y : ℝ) : charWave (x+y) = charWave x * charWave y := by
  rw [charWave,ofReal_add,add_mul,Complex.exp_add]; rfl

theorem charWave_small {x : ℝ} (hx : |x| ≤ 1) :
    ‖charWave x - (1 + (x:ℂ)*I - x^2/2)‖ ≤ |x| ^ 3 := by
  have hn : ‖(x:ℂ)*I‖ = |x| := by simp
  have he := Complex.exp_bound (x := (x:ℂ)*I) (hn.le.trans hx) (show 0 < 3 by decide)
  rw [hn] at he
  have hq : (∑ m ∈ Finset.range 3, ((x:ℂ)*I)^m / (m.factorial : ℂ)) =
      1 + (x:ℂ)*I - x^2/2 := by
    norm_num [sum_range_succ,Nat.factorial,mul_pow,Complex.I_sq]
    ring
  rw [hq] at he
  refine he.trans (mul_le_of_le_one_right (by positivity) ?_)
  norm_num [Nat.factorial]

theorem charWave_large {x : ℝ} (hx : 1 ≤ |x|) :
    ‖charWave x - (1 + (x:ℂ)*I - x^2/2)‖ ≤ 4 * x^2 := by
  have he := (norm_sub_le (charWave x) (1 + (x:ℂ)*I - x^2/2)).trans
    (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)))
  norm_num [norm_mul,norm_div,norm_pow] at he
  nlinarith [sq_abs x]

def charWeight (u x : ℝ) := min 1 |u * x|

theorem charWeight_nonneg (u x : ℝ) : 0 ≤ charWeight u x := le_min zero_le_one (abs_nonneg _)
theorem charWeight_le (u x : ℝ) : charWeight u x ≤ 1 := min_le_left _ _

def charTaylor (u x : ℝ) : ℂ := 1 + ((u:ℂ)*I)*x - ((u:ℂ)^2/2)*((x^2:ℝ):ℂ)

theorem charWave_taylor (u x : ℝ) :
    ‖charWave (u*x) - charTaylor u x‖ ≤ 4*u^2*charWeight u x*x^2 := by
  have he : charTaylor u x = 1 + ((u*x:ℝ):ℂ)*I - ((u*x:ℝ):ℂ)^2/2 := by
    simp only [charTaylor,ofReal_mul,ofReal_pow]; ring
  rw [he,charWeight,show 4*u^2*min 1 |u*x| *x^2 = 4*min 1 |u*x| *(u*x)^2 by ring]
  rcases le_total |u*x| 1 with h|h
  · rw [min_eq_right h]
    apply (charWave_small h).trans
    rw [pow_succ,sq_abs]
    nlinarith [mul_nonneg (sq_nonneg (u*x)) (abs_nonneg (u*x))]
  rw [min_eq_left h,mul_one]
  exact charWave_large h

end Kawasaki
