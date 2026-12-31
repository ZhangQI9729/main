import Kawasaki.Tanh

/-! A global cubic loss in the increment of tanh. -/
open Real
noncomputable section
namespace Kawasaki

theorem tanh_gap {x y : ℝ} (h : y ≤ x) :
    tanh x - tanh y + (tanh x - tanh y)^3/12 ≤ x-y := by
  let f := fun t : ℝ => t - tanh t - (tanh t)^3/3
  have hd (t : ℝ) : HasDerivAt f ((tanh t)^4) t := by
    have he := ((hasDerivAt_id' t).sub (tanh_deriv t)).sub
      (((tanh_deriv t).pow 3).div_const 3)
    convert he using 1
    norm_num
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg
    (fun t => (hd t).differentiableAt) (fun t => by rw [(hd t).deriv]; positivity)
  have he := hm h
  unfold f at he
  linarith [mul_nonneg (sub_nonneg.mpr (tanh_strict.monotone h))
    (sq_nonneg (tanh x + tanh y))]

theorem tanh_contract {x y u w β : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 4)
    (hw : |w| ≤ u/8) (ht : β-1 ≤ u^2/1000)
    (ha : x-y ≤ β*(u+w)) :
    tanh x - tanh y - w ≤ u - u^3/128 := by
  have hw' := abs_le.mp hw
  rcases le_or_gt (tanh x - tanh y) (u/2) with h|h
  · have hs := pow_le_pow_left₀ hu hu' 2
    linarith [mul_le_mul_of_nonneg_right hs hu]
  · have hx : y ≤ x := tanh_strict.le_iff_le.mp (by linarith)
    have hg := tanh_gap hx
    have hl := pow_le_pow_left₀ (by linarith : 0 ≤ u/2) h.le 3
    have he := mul_le_mul_of_nonneg_right ht (show 0 ≤ u+w by linarith)
    linarith [mul_le_mul_of_nonneg_left hw'.2 (sq_nonneg u),pow_nonneg hu 3]

end Kawasaki
