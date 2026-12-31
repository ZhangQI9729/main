import Kawasaki.KernelShift

/-! Positive overlap of a kernel with a translate controls the distance of
its symbol to both endpoints of [-1,1]. This covers the intermediate annulus. -/
open Finset
noncomputable section
namespace Kawasaki
variable {N : ℕ}

theorem mode_dist (k x d : Grid N) : ‖mode k (x+d) - mode k x‖ = ‖mode k d - 1‖ := by
  rw [mode_add, ← mul_sub_one, norm_mul, mode_norm, one_mul]

theorem mode_triangle (k x d : Grid N) (c : ℂ) :
    ‖mode k d - 1‖^2 ≤ 2*‖mode k (x+d) - c‖^2 + 2*‖mode k x - c‖^2 := by
  rw [← mode_dist k x]
  have ht := norm_sub_le (mode k (x+d) - c) (mode k x - c)
  rw [sub_sub_sub_cancel_right] at ht
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) ht 2,
    sq_nonneg (‖mode k (x+d)-c‖ - ‖mode k x-c‖)]

namespace Kac
variable (K : Kac (Grid N))

theorem weighted_mode (k : Grid N) {r : ℝ} (hr : r^2 = 1) :
    ∑ x, K.K 0 x * ‖mode k x - (r : ℂ)‖^2 = 2*(1-r*K.symbol k) := by
  have he (x : Grid N) : ‖mode k x - (r : ℂ)‖^2 = 2*(1-r*(mode k x).re) := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, mode_norm,
      Complex.normSq_ofReal, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    nlinarith
  calc
    _ = ∑ x, (2*K.K 0 x - 2*r*(K.K 0 x * (mode k x).re)) := by
      refine sum_congr rfl fun x _ => ?_
      rw [he]; ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, K.mass, symbol]; ring

theorem overlap_mass {d : Grid N} (hd : shiftCost (K.K 0) d ≤ 1/2) :
    1/2 ≤ ∑ x, min (K.K 0 x) (K.K 0 (x+d)) := by
  have h : ∑ x, (K.K 0 x - |K.K 0 (x+d) - K.K 0 x|) ≤
      ∑ x, min (K.K 0 x) (K.K 0 (x+d)) := by
    refine sum_le_sum fun x _ => le_min (sub_le_self _ (abs_nonneg _)) ?_
    linarith [neg_le_abs (K.K 0 (x+d) - K.K 0 x)]
  rw [sum_sub_distrib, K.mass] at h
  unfold shiftCost at hd
  linarith

theorem overlap_gap {d : Grid N} (hd : shiftCost (K.K 0) d ≤ 1/2)
    (k : Grid N) {r : ℝ} (hr : r^2 = 1) :
    ‖mode k d - 1‖^2 ≤ 16*(1-r*K.symbol k) := by
  let H (x : Grid N) := K.K 0 x * ‖mode k x - (r : ℂ)‖^2
  have he : ∑ x, H (x+d) = ∑ x, H x := Equiv.sum_comp (Equiv.addRight d) H
  have h :
      1/2 * ‖mode k d - 1‖^2 ≤ 2 * ∑ x, H (x+d) + 2 * ∑ x, H x := by
    apply (mul_le_mul_of_nonneg_right (K.overlap_mass hd) (sq_nonneg _)).trans
    rw [sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have hm := le_min (K.nonneg 0 x) (K.nonneg 0 (x+d))
    apply (mul_le_mul_of_nonneg_left (mode_triangle k x d r) hm).trans
    rw [mul_add, mul_left_comm _ 2, mul_left_comm _ 2]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) (by norm_num))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (min_le_left _ _) (sq_nonneg _)) (by norm_num))
  rw [he] at h
  unfold H at h
  rw [K.weighted_mode k hr] at h
  linarith

end Kac
end Kawasaki
