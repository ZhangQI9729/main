import Kawasaki.PastSample
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Stable scalar convolution from the infinite past. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {a s t C : ℝ} {u : ℝ → ℝ}

def pastExp (a : ℝ) (u : ℝ → ℝ) (t : ℝ) :=
  ∫ r in Iic t, exp (a*(r-t))*u r

theorem pastExp_shift (a : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    pastExp a u t = pastExp a (fun r => u (t+r)) 0 := by
  unfold pastExp
  rw [← integral_indicator measurableSet_Iic,← integral_add_left_eq_self _ t]
  simp only [← Set.indicator_comp_right (fun x => t+x),preimage_const_add_Iic,sub_self,
    Function.comp_def,add_sub_cancel_left,sub_zero,integral_indicator measurableSet_Iic]

theorem pastExp_int (ha : 0 < a) (hm : Measurable u) (hu : ∀ r, |u r| ≤ C) (t : ℝ) :
    IntegrableOn (fun r => exp (a*r)*u r) (Iic t) := by
  apply ((integrableOn_exp_mul_Iic ha t).integrable.mul_const C).mono'
    (((measurable_const.mul measurable_id).exp.mul hm).aestronglyMeasurable)
  exact ae_of_all _ fun r => by
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hu r) (exp_pos _).le

theorem pastExp_eq (a : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    pastExp a u t = exp (-(a*t)) * ∫ r in Iic t, exp (a*r)*u r := by
  rw [pastExp,← integral_const_mul]
  congr 1
  funext r
  rw [← mul_assoc,← exp_add]
  ring_nf

theorem pastExp_abs (ha : 0 < a) (hu : ∀ r, |u r| ≤ C) (t : ℝ) :
    |pastExp a u t| ≤ C/a := by
  rw [pastExp_shift,pastExp]
  simp only [sub_zero]
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Iic ha 0).integrable.mul_const C) ?_).trans
  · rw [integral_mul_const,integral_exp_mul_Iic ha,mul_zero,exp_zero]
    exact le_of_eq (by ring)
  exact ae_of_all _ fun r => by
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hu (t+r)) (exp_pos _).le

theorem pastExp_split (ha : 0 < a) (hm : Measurable u) (hu : ∀ r, |u r| ≤ C) (s t : ℝ) :
    pastExp a u t = exp (a*(s-t))*pastExp a u s + ∫ r in s..t, exp (a*(r-t))*u r := by
  have he : (∫ r in s..t, exp (a*(r-t))*u r) =
      exp (-(a*t)) * ∫ r in s..t, exp (a*r)*u r := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [← mul_assoc,← exp_add]
    ring_nf
  rw [he,← intervalIntegral.integral_Iic_sub_Iic (pastExp_int ha hm hu s) (pastExp_int ha hm hu t),
    pastExp_eq,pastExp_eq,← mul_assoc,← exp_add,show a*(s-t)+-(a*s) = -(a*t) by ring]
  ring

theorem pastExp_diff (ha : 0 < a) (hm : Measurable u) (hu : ∀ r, |u r| ≤ C)
    (hst : s ≤ t) : |pastExp a u t - pastExp a u s| ≤ 2*C*(t-s) := by
  rw [pastExp_split ha hm hu s t,add_sub_right_comm,← sub_one_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hst))))]
  have he : -(exp (a*(s-t))-1) ≤ a*(t-s) := by linarith [add_one_le_exp (a*(s-t))]
  have hi : |∫ r in s..t, exp (a*(r-t))*u r| ≤ C*(t-s) := by
    rw [← Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr hst)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [Set.uIoc_of_le hst] at hr
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hr.2)))).trans (hu r)
  apply (add_le_add (mul_le_mul he (pastExp_abs ha hu s) (abs_nonneg _)
    (mul_nonneg ha.le (sub_nonneg.mpr hst))) hi).trans
  exact le_of_eq (by field_simp; ring)

end Kawasaki
