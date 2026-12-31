import Kawasaki.PowerSlope

/-! Second-order bound for real powers in the jump estimate. -/
open Real
noncomputable section
namespace Kawasaki
variable {p : ℝ}

def taylorCost (p : ℝ) := p*(p-1)*2^(p-2)

theorem taylorCost_pos (hp : 2 ≤ p) : 0 < taylorCost p := by
  have : 0 < p := by linarith
  have : 0 < p-1 := by linarith
  unfold taylorCost
  positivity

def powerError (p x y : ℝ) := |x+y|^p - |x|^p - powerSlope p x * y

theorem power_step {x : ℝ} (hx : 0 ≤ x) (hp : 2 ≤ p) : x^p = x^(p-2)*x^2 := by
  rw [← Real.rpow_two,← Real.rpow_add' hx (by linarith : p-2+2 ≠ 0),sub_add_cancel]

theorem power_taylor (hp : 2 ≤ p) (x y : ℝ) :
    |powerError p x y| ≤ taylorCost p * (|x|^(p-2)*y^2+|y|^p) := by
  have h₁ : 1 < p := by linarith
  have h₂ : 0 ≤ p-2 := sub_nonneg.mpr hp
  let f (t : ℝ) := x+t*y
  have hf (t : ℝ) : HasDerivAt f y t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const y).const_add x
  have hd (t : ℝ) : HasDerivAt (fun s => |f s|^p) (powerSlope p (f t)*y) t := by
    simpa only [Real.norm_eq_abs,powerSlope,Function.comp_def] using
      (hasDerivAt_norm_rpow (f t) h₁).comp t (hf t)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun s => |f s|^p)
    (fun t => powerSlope p (f t)*y) zero_lt_one
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn (fun t _ => hd t)
  have hd' (t : ℝ) : HasDerivAt (fun s => powerSlope p (f s))
      (p*(p-1)*|f t|^(p-2)*y) t := (powerSlope_deriv hp (f t)).comp t (hf t)
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope (fun t => powerSlope p (f t))
    (fun t => p*(p-1)*|f t|^(p-2)*y) hu.1
    (continuous_iff_continuousAt.mpr fun t => (hd' t).continuousAt).continuousOn (fun t _ => hd' t)
  have hf₀ : f 0 = x := by simp [f]
  have hf₁ : f 1 = x+y := by simp [f]
  rw [hf₀,hf₁,sub_zero,div_one] at he
  rw [hf₀,sub_zero,eq_div_iff hu.1.ne'] at hv'
  have ht : powerError p x y = p*(p-1)*|f v|^(p-2)*u*y^2 := by
    rw [powerError,← he,← sub_mul,← hv']; ring
  have hm : |f v| ≤ |x|+|y| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos hv.1]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) (hv.2.trans hu.2).le)
  have hl := (rpow_le_rpow (abs_nonneg _) hm h₂).trans
    (sum_power_bound (abs_nonneg _) (abs_nonneg _) h₂)
  have hh : 0 < p*(p-1) := mul_pos (by linarith) (by linarith)
  rw [ht,abs_of_nonneg (by have := hu.1; positivity),power_step (abs_nonneg y) hp,sq_abs]
  apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (mul_nonneg hh.le (rpow_nonneg (abs_nonneg _) _)) hu.2.le) (sq_nonneg y)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hh.le) (sq_nonneg y)).trans
  exact le_of_eq (by unfold taylorCost; ring)

end Kawasaki
