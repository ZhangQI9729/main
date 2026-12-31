import Kawasaki.Reversal

/-! A pathwise inequality for Doob's maximal estimate, valid for every
real exponent p ≥ 2. The running maximum will first be truncated. -/
open Real
noncomputable section
namespace Kawasaki

theorem rpow_step {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) : x^p = x*x^(p-1) := by
  exact (show x^p = x^((1:ℝ)+(p-1)) by ring_nf).trans
    ((Real.rpow_add' hx (by linarith : (1:ℝ)+(p-1) ≠ 0)).trans (by rw [Real.rpow_one]))

theorem power_increment {x y p : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hp : 2 ≤ p) :
    y^p - x^p ≤ 2*(y^(p-1)-x^(p-1))*y := by
  have hy := hx.trans hxy
  have hl : x^(p-1)*y ≤ y^(p-1)*x := by
    rw [rpow_step hx (by linarith : 0 < p-1),rpow_step hy (by linarith : 0 < p-1)]
    linarith [mul_le_mul_of_nonneg_left (rpow_le_rpow hx hxy (by linarith : 0 ≤ p-1-1))
      (mul_nonneg hx hy)]
  rw [rpow_step hx (by linarith : 0 < p),rpow_step hy (by linarith : 0 < p)]
  linarith [mul_nonneg (sub_nonneg.mpr hxy)
    (sub_nonneg.mpr (rpow_le_rpow hx hxy (by linarith : 0 ≤ p-1)))]

theorem power_max_step {x y z p : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ max x z)
    (hp : 2 ≤ p) :
    y^p - x^p ≤ 2*((y^(p-1)-x^(p-1))*z) := by
  rcases hxy.eq_or_lt with rfl|h
  · simp
  have hz := (le_max_iff.mp hy).resolve_left h.not_ge
  apply (power_increment hx hxy hp).trans
  linarith [mul_le_mul_of_nonneg_left hz
    (sub_nonneg.mpr (rpow_le_rpow hx hxy (by linarith : 0 ≤ p-1)))]

theorem power_absorb {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 2 ≤ p) :
    4*(x^(p-1)*y) ≤ x^p + 4^p * y^p := by
  rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hy]
  rcases le_total (4*y) x with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [rpow_step hx (by linarith : 0 < p)]
    linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ x^(p-1))]
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [rpow_step (by positivity : 0 ≤ 4*y) (by linarith : 0 < p)]
    linarith [mul_le_mul_of_nonneg_left (rpow_le_rpow hx h (by linarith : 0 ≤ p-1)) hy]

end Kawasaki
