import Kawasaki.BandOverlap

/-! Comparison of dyadic and Laplacian weights on the support of a
block. The estimates are uniform in both the grid size and level. -/
open Finset Real
noncomputable section
namespace Kawasaki

theorem power_ratio {x y A : ℝ} (hx : 0 < x) (hy : 0 < y) (hA : 0 < A)
    (hxy : x ≤ A*y) (hyx : y ≤ A*x) (s : ℝ) : x^s ≤ A^|s| * y^s := by
  rcases le_or_gt 0 s with hs|hs
  · rw [abs_of_nonneg hs,← Real.mul_rpow hA.le hy.le]
    exact Real.rpow_le_rpow hx.le hxy hs
  rw [abs_of_neg hs,Real.rpow_neg hA.le,le_inv_mul_iff₀ (by positivity),
    ← Real.mul_rpow hA.le hx.le]
  exact Real.rpow_le_rpow_of_nonpos hy hyx hs.le

def sobConstant := 1+4096*π^2

theorem sobConstant_ge : 1 ≤ sobConstant := by
  unfold sobConstant
  exact le_add_of_nonneg_right (by positivity)

theorem sobConstant_pos : 0 < sobConstant := one_pos.trans_le sobConstant_ge

theorem omega_len (k : Frequency) : omega k = 4*π^2*freqLen k^2 := by
  rw [omega_eq,freqLen_sq]

theorem omega_weight_pos (k : Frequency) : 0 < 1 + omega k := by
  have := omega_nonneg k
  positivity

theorem weight_double (s : ℝ) (j : ℕ) : dyadicWeight (2*s) j = (((2:ℝ)^j) ^ (2:ℕ))^s := by
  rw [weight_rpow,← Real.rpow_natCast_mul (x := (2:ℝ)^j) (by positivity)]
  norm_num

variable {ρ : Plane → ℝ} {k : Frequency} {N j : ℕ}
namespace Cutoff
variable (h : Cutoff ρ)
include h

theorem grid_weight (hk : k ∈ freqBox N) (hj : j ∈ gridLevels N) (hn : gridBand ρ N j k ≠ 0) :
    ((2:ℝ)^j)^2 ≤ 1 + omega k ∧ 1 + omega k ≤ sobConstant * ((2:ℝ)^j)^2 := by
  constructor
  · cases j with
    | zero => simpa using omega_nonneg k
    | succ j =>
      have hl := h.gridBand_lower hj hn
      rw [pow_succ (2:ℝ) j,mul_pow,omega_len]
      have hp : 1 ≤ π^2 := one_le_pow₀ (by linarith [Real.two_le_pi])
      linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (freqLen k)),
        pow_le_pow_left₀ (by positivity) hl.le 2]
  have hu := pow_le_pow_left₀ (freqLen_nonneg k) (h.gridBand_extent hk hj hn) 2
  rw [mul_pow] at hu
  rw [omega_len, sobConstant]
  have ht : 1 ≤ ((2:ℝ)^j)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg π)]

theorem grid_weight_compare (hk : k ∈ freqBox N) (hj : j ∈ gridLevels N)
    (hn : gridBand ρ N j k ≠ 0) (s : ℝ) :
    (1+omega k)^s ≤ sobConstant^|s| * dyadicWeight (2*s) j ∧
    dyadicWeight (2*s) j ≤ sobConstant^|s| * (1+omega k)^s := by
  obtain ⟨hl,hu⟩ := h.grid_weight hk hj hn
  have hl' := hl.trans (le_mul_of_one_le_left (omega_weight_pos k).le sobConstant_ge)
  rw [weight_double]
  exact ⟨power_ratio (omega_weight_pos k) (by positivity) sobConstant_pos hu hl' _,
    power_ratio (by positivity) (omega_weight_pos k) sobConstant_pos hl' hu _⟩

theorem grid_weight_sum (hk : k ∈ freqBox N) (s : ℝ) :
    let W := ∑ j ∈ gridLevels N, dyadicWeight (2*s) j * gridBand ρ N j k ^ 2
    (1+omega k)^s ≤ 2 * sobConstant^|s| * W ∧ W ≤ sobConstant^|s| * (1+omega k)^s := by
  dsimp only
  obtain ⟨hl,hu⟩ := h.gridBand_square N k
  have hw := omega_weight_pos k
  have hc := sobConstant_pos
  constructor
  · apply le_trans (le_mul_of_one_le_right (by positivity : 0 ≤ (1+omega k)^s) hl)
    rw [mul_left_comm _ 2,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun j hj => ?_
    by_cases hn : gridBand ρ N j k = 0
    · simp [hn]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.grid_weight_compare hk hj hn s).1 (sq_nonneg _)
  · apply le_trans _ (mul_le_of_le_one_right (by positivity : 0 ≤ sobConstant^|s| * (1+omega k)^s) hu)
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    by_cases hn : gridBand ρ N j k = 0
    · simp [hn]
    exact mul_le_mul_of_nonneg_right (h.grid_weight_compare hk hj hn s).2 (sq_nonneg _)

end Cutoff
end Kawasaki
