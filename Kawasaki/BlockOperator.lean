import Kawasaki.GridRestriction

/-! Uniform sup-norm estimates for the continuous dyadic blocks,
and the two grid levels needed for the high-frequency extension. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {N j : ℕ} {k : Frequency} {u : Spectrum}

theorem block_add (ρ : Plane → ℝ) (j : ℕ) (u w : Spectrum) :
    block ρ j (u+w) = block ρ j u + block ρ j w := by
  ext v
  simp only [block, trigSum_eval, Pi.add_apply, mul_add, add_mul,
    sum_add_distrib, ContinuousMap.add_apply]

theorem Cutoff.lowPass_on (h : Cutoff ρ) {J : ℝ} (hJ : 0 < J) {S : Finset Frequency}
    (hs : ∀ k, cutSymbol ρ J k ≠ 0 → k ∈ S) (u : Spectrum) :
    lowPass ρ J u = trigSum S (cutSpectrum ρ J u) := by
  apply trigSum_of_covers (h.cut_covers hJ _)
  intro k hk
  have he := not_ne_iff.mp (mt (hs k) hk)
  simp [cutSpectrum,he]

namespace Cutoff
variable (h : Cutoff ρ)
include h

theorem lowPass_dyadic {j n : ℕ} (hj : j ≤ n) (u : Spectrum) :
    lowPass ρ (2^j) u = trigSum (freqBox (2^(n+1))) (cutSpectrum ρ (2^j) u) := by
  apply h.lowPass_on (by positivity)
  intro k hk
  apply mem_freqBox.mpr
  apply inBox_of_freqLen
  push_cast
  rw [pow_succ']
  exact (le_of_not_ge (mt (h.zero (by positivity : 0 < (2:ℝ)^j)) hk)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hj) (by norm_num))

theorem block_diff (j : ℕ) (u : Spectrum) :
    block ρ (j+1) u = lowPass ρ (2^(j+1)) u - lowPass ρ (2^j) u := by
  rw [h.lowPass_dyadic le_rfl, h.lowPass_dyadic (Nat.le_succ j)]
  ext v
  simp only [block,band,trigSum_eval,cutSpectrum,ContinuousMap.sub_apply,Complex.ofReal_sub,
    sub_mul,sum_sub_distrib]

theorem lowPass_bound (j : ℕ) (f : C(Torus,ℂ)) :
    ‖lowPass ρ (2^j) (fourierT f)‖ ≤ h.smoothC*‖f‖ :=
  (h.lowPass_norm (by positivity) f).trans
    (mul_le_mul_of_nonneg_right ((Classical.choose_spec h.kernel_L1).2 _
      (one_le_pow₀ (by norm_num))) (norm_nonneg _))

theorem block_bound (j : ℕ) (f : C(Torus,ℂ)) :
    ‖block ρ j (fourierT f)‖ ≤ 2*h.smoothC*‖f‖ := by
  cases j with
  | zero =>
    have he := h.lowPass_bound 0 f
    rw [h.lowPass_dyadic le_rfl, pow_zero] at he
    apply le_trans he
    linarith [mul_nonneg h.smoothC_pos.le (norm_nonneg f)]
  | succ j =>
    rw [h.block_diff]
    apply (norm_sub_le _ _).trans
    linarith [h.lowPass_bound (j+1) f,h.lowPass_bound j f]

theorem high_band (hj : gridTop N < j) (hk : band ρ j k ≠ 0) :
    gridBand ρ N (gridTop N) k + gridBand ρ N (gridTop N+1) k = 1 := by
  rw [gridBand_last,Pi.sub_apply, gridBand,if_pos le_rfl]
  have he : band ρ (gridTop N) k = cutSymbol ρ (2^gridTop N) k := by
    cases j with
    | zero => omega
    | succ j =>
      have hl := lt_of_not_ge (mt h.band_lower hk)
      generalize gridTop N = i at *
      cases i with
      | zero => rw [band,pow_zero]
      | succ i =>
        have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : i+1 ≤ j)
        rw [pow_succ'] at hu
        simp only [band,h.zero (by positivity) (hu.trans hl.le),sub_zero]
  rw [he]
  ring

theorem high_blocks (hj : gridTop N < j) (f : Grid N → ℂ) :
    block ρ j (fourierT (extension f)) =
      block ρ j (fourierT (extension (gridBlock ρ (gridTop N) f))) +
      block ρ j (fourierT (extension (gridBlock ρ (gridTop N+1) f))) := by
  rw [← block_add]
  unfold block
  congr 1
  funext k
  rw [Pi.add_apply,gridBlock,gridBlock,gridOp_ext_coeff,gridOp_ext_coeff,
    ← add_mul,← Complex.ofReal_add]
  by_cases hk : band ρ j k = 0
  · simp [hk]
  rw [h.high_band hj hk,Complex.ofReal_one,one_mul]

theorem block_above_grid (hj : gridTop N+6 < j) (f : Grid N → ℂ) :
    block ρ j (fourierT (extension f)) = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    ext v
    rw [h.block_on (extension_covers f),trigSum_eval,ContinuousMap.zero_apply]
    refine sum_eq_zero fun k hk => ?_
    have hl := (grid_ceiling N k hk).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : gridTop N+6 ≤ j))
    simp [h.band_lower hl]

end Cutoff
end Kawasaki
