import Kawasaki.LittleIdentification

/-! §2, §5. A band-limited function costs at most ε^(-s) when estimated
in supremum norm from the negative Besov norm of its extension. -/
open Real Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} (h : Cutoff ρ) {s : ℝ} {N : ℕ}

def extendField (s : ℝ) (f : Grid N → ℝ) : Little h s :=
  encode h s (freqBox N) (fourierT (extension (fun x => (f x : ℂ))))

theorem extendField_coeff (s : ℝ) (f : Grid N → ℝ) (k : Frequency) :
    coeff h s (extendField h s f) k =
      if k ∈ freqBox N then dft (fun x => (f x : ℂ)) (index N k) else 0 := by
  rw [extendField, coeff_finite h s (extension_covers _), extension_coeff]

theorem weight_sum (hs : 0 < s) (N : ℕ) :
    ∑ j ∈ range (boxLevel N + 1), dyadicWeight s j ≤
      4^s / (2^s - 1) * mesh N ^ (-s) := by
  have h2 := Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hs
  have he := mesh_pos N
  have ht := Real.rpow_le_rpow (by positivity) (level_upper N) hs.le
  unfold dyadicWeight
  rw [geom_sum_eq h2.ne', ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
    mul_comm s, Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),
    Real.rpow_neg he.le, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith)]
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) (by positivity), Real.inv_rpow he.le] at ht
  linarith

theorem extension_sup (hs : 0 < s) (f : Grid N → ℝ) :
    ‖extension (fun x => (f x : ℂ))‖ ≤
      4^s / (2^s - 1) * mesh N ^ (-s) * ‖extendField h (-s) f‖ := by
  let F := extension (fun x => (f x : ℂ))
  have hc (j : ℕ) :
      ‖block ρ j (fourierT F)‖ ≤ dyadicWeight s j * ‖extendField h (-s) f‖ := by
    simpa only [neg_neg] using finite_block_le h (-s) (extension_covers (fun x => (f x : ℂ))) j
  conv_lhs => rw [← h.extension_blocks (fun x => (f x : ℂ))]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun j _ => hc j)).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (weight_sum hs N) (norm_nonneg _)

theorem grid_sup (hs : 0 < s) (f : Grid N → ℝ) (x : Grid N) :
    |f x| ≤ 4^s / (2^s - 1) * mesh N ^ (-s) * ‖extendField h (-s) f‖ := by
  have hh := ((extension (fun x => (f x : ℂ))).norm_coe_le_norm
    (gridPoint x)).trans (extension_sup h hs f)
  rwa [extension_restrict, Complex.norm_real, Real.norm_eq_abs] at hh

def coefficientCost (s : ℝ) (k : Frequency) :=
  ∑ j ∈ range (modeLevel k + 1), dyadicWeight (-s) j

theorem coefficientCost_nonneg (s : ℝ) (k : Frequency) : 0 ≤ coefficientCost s k :=
  sum_nonneg fun _ _ => (weight_pos _ _).le

theorem coeff_norm (s : ℝ) (v : Little h s) (k : Frequency) :
    ‖coeff h s v k‖ ≤ coefficientCost s k * ‖v‖ := by
  conv_lhs => rw [← h.coeff_recover (coeff h s v) (modeLevel k) (modeLevel_covers k)]
  rw [coefficientCost, sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ =>
    (fourierT_le _ _).trans (block_le h s j v))

end Kawasaki
