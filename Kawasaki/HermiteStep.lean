import Kawasaki.RadiusWeight
import Mathlib.Tactic.IntervalCases

/-! A simultaneous difference bound through order three, allowing the variance to change. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki

theorem hermite_step {x y c d A t : ℝ} {m : ℕ} (hm : m ≤ 3) (hA : 1 ≤ A)
    (ht : 0 ≤ t) (hx : |x| ≤ A) (hy : |y| ≤ A) (hd : |d| ≤ A)
    (hu : |x-y| ≤ A*t) (hv : |c-d| ≤ A*t) :
    |H m x c - H m y d| ≤ 9*A^3*t := by
  have ha : 0 < A := by linarith
  have h₁ : A*t ≤ A^2*t := by gcongr; exact le_self_pow₀ hA (by decide)
  have h₂ : A^2*t ≤ A^3*t := by gcongr <;> first | assumption | norm_num
  interval_cases m
  · simp only [H_zero,sub_self,abs_zero]; positivity
  · rw [H_one,H_one]
    linarith [show 0 ≤ A^3*t by positivity]
  · rw [H_two,H_two,show x^2-c-(y^2-d) = (x+y)*(x-y)-(c-d) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    calc
      _ ≤ (A+A)*(A*t)+A*t := by gcongr; exact (abs_add_le _ _).trans (add_le_add hx hy)
      _ ≤ _ := by linarith [show 0 ≤ A^3*t by positivity]
  · have hf : |x^2+x*y+y^2-3*d| ≤ A^2+A*A+A^2+3*A := by
      refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
      refine (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans ?_
      rw [abs_pow,abs_pow,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
      gcongr
    rw [H_three,H_three,show x^3-3*c*x-(y^3-3*d*y) =
      (x^2+x*y+y^2-3*d)*(x-y)-3*(c-d)*x by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    calc
      _ ≤ (A^2+A*A+A^2+3*A)*(A*t) + 3*(A*t)*A := by gcongr
      _ ≤ _ := by linarith

theorem hermite_radius_bound {x y c d C J z : ℝ} {m : ℕ} (hm : m ≤ 3) (hC : 1 ≤ C)
    (hj : 1 ≤ J) (hz : 0 ≤ z) (hx : |x| ≤ C*J^(1/12:ℝ)*z)
    (hy : |y| ≤ C*J^(1/12:ℝ)*z) (hd : |d| ≤ C*J^(1/12:ℝ))
    (hu : |x-y| ≤ C*J^(1/12:ℝ)*z/√J) (hv : |c-d| ≤ C/J) :
    |H m x c - H m y d| ≤ J^(-(1/4):ℝ) * (9*C^3*(1+z)^3) := by
  let A := C*J^(1/12:ℝ)*(1+z)
  have h₁ := one_le_rpow hj (by norm_num : (0:ℝ)≤1/12)
  have hj' : 0 < J := by linarith
  have hc : 0 < C := by linarith
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC h₁) (by linarith)
  have hB : C*J^(1/12:ℝ)*z ≤ A := by unfold A; gcongr; linarith
  have hD : C*J^(1/12:ℝ) ≤ A := le_mul_of_one_le_right (by positivity) (by linarith)
  have hE : C/J ≤ A*(√J)⁻¹ := by
    rw [← div_eq_mul_inv]
    have hd' : √J ≤ J := Real.sqrt_le_iff.mpr ⟨hj'.le,by nlinarith⟩
    have hC' := (le_mul_of_one_le_right hc.le h₁).trans hD
    gcongr
  refine (hermite_step hm hA (by positivity) (hx.trans hB) (hy.trans hB) (hd.trans hD)
    (hu.trans (by rw [← div_eq_mul_inv]; gcongr)) (hv.trans hE)).trans_eq ?_
  unfold A
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hj'.le,Real.sqrt_eq_rpow,
    ← Real.rpow_neg hj'.le]
  have he : (1/12:ℝ)*(3:ℕ) + -(1/2) = -(1/4) := by norm_num
  rw [← he,Real.rpow_add hj']
  ring

end Kawasaki

