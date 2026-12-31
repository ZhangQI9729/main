import Kawasaki.KernelL1

/-! §2, l:smoothapprox. Work directly with the Fourier sequence. A bound
on every weighted block is a bound in the large Besov space. -/
open MeasureTheory Finset Filter Real
open scoped Topology
noncomputable section
namespace Kawasaki

def blockSize (ρ : Plane → ℝ) (s : ℝ) (u : Spectrum) (j : ℕ) :=
  dyadicWeight s j * ‖block ρ j u‖

def BesovBound (ρ : Plane → ℝ) (s : ℝ) (u : Spectrum) (M : ℝ) :=
  ∀ j, blockSize ρ s u j ≤ M

def Vanishing (ρ : Plane → ℝ) (s : ℝ) (u : Spectrum) :=
  Tendsto (blockSize ρ s u) atTop (𝓝 0)

def smoothApprox {ρ : Plane → ℝ} (h : Cutoff ρ) (s J : ℝ) (u : Spectrum) : Little h s :=
  encode h s (freqBox ⌈2*J⌉₊) (cutSpectrum ρ J u)

variable {ρ : Plane → ℝ} {s J η M B : ℝ} {u w : Spectrum}

theorem blockSize_nonneg (ρ : Plane → ℝ) (s : ℝ) (u : Spectrum) (j : ℕ) :
    0 ≤ blockSize ρ s u j := mul_nonneg (weight_pos _ _).le (norm_nonneg _)

theorem BesovBound.nonneg (hu : BesovBound ρ s u M) : 0 ≤ M :=
  (blockSize_nonneg _ _ _ 0).trans (hu 0)

theorem block_sub (ρ : Plane → ℝ) (j : ℕ) (u w : Spectrum) :
    block ρ j (u-w) = block ρ j u - block ρ j w := by
  ext v
  simp only [block, trigSum_eval, Pi.sub_apply, mul_sub, sub_mul,
    sum_sub_distrib, ContinuousMap.sub_apply]

theorem blockSize_sub (ρ : Plane → ℝ) (s : ℝ) (u w : Spectrum) (j : ℕ) :
    blockSize ρ s (u-w) j ≤ blockSize ρ s u j + blockSize ρ s w j := by
  simp only [blockSize, block_sub, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_pos _ _).le

theorem BesovBound.sub (hu : BesovBound ρ s u M) (hw : BesovBound ρ s w B) :
    BesovBound ρ s (u-w) (M+B) :=
  fun j => (blockSize_sub _ _ _ _ _).trans (add_le_add (hu j) (hw j))

theorem blockSize_loss (ρ : Plane → ℝ) (s η : ℝ) (u : Spectrum) (j : ℕ) :
    blockSize ρ (s-η) u j = ((2:ℝ)^j)⁻¹ ^ η * blockSize ρ s u j := by
  rw [blockSize, blockSize, Real.inv_rpow (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_comm (j:ℝ), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  simp only [dyadicWeight, Real.rpow_sub (by norm_num : (0:ℝ) < 2), div_eq_mul_inv]
  ring

variable (h : Cutoff ρ)

theorem coeff_sub (s : ℝ) (v w : Little h s) :
    coeff h s (v-w) = coeff h s v - coeff h s w := by
  funext k
  have he (j : ℕ) : piece h s j (v-w) = piece h s j v - piece h s j w := rfl
  simp only [coeff, he, fourierT_sub, mul_sub, sum_sub_distrib, Pi.sub_apply]

theorem little_bound (s : ℝ) (v : Little h s) :
    BesovBound ρ s (coeff h s v) ‖v‖ :=
  (little_norm_le h s (norm_nonneg _)).mp le_rfl

theorem little_of_bound {v : Little h s} (hb : BesovBound ρ s (coeff h s v) M) :
    ‖v‖ ≤ M := (little_norm_le h s hb.nonneg).mpr hb

theorem smooth_coeff (s : ℝ) (hJ : 0 < J) (u : Spectrum) :
    coeff h s (smoothApprox h s J u) = cutSpectrum ρ J u :=
  coeff_finite h s (h.cut_covers hJ _)

theorem smooth_cont (s J : ℝ) : Continuous (smoothApprox h s J) :=
  (encode_cont h s _).comp (continuous_pi fun i => continuous_const.mul (continuous_apply i))

namespace Cutoff
include h

theorem block_fixed (hJ : 0 < J) {j : ℕ} (hj : 2*(2:ℝ)^j ≤ J) (u : Spectrum) :
    block ρ j (cutSpectrum ρ J u) = block ρ j u := by
  unfold block
  congr 1
  funext k
  by_cases hk : freqLen k ≤ J
  · simp [cutSpectrum,h.one hJ hk]
  simp [h.band_upper (hj.trans (le_of_not_ge hk))]

def smoothC (h : Cutoff ρ) := Classical.choose h.kernel_L1

theorem smoothC_pos : 0 < h.smoothC := (Classical.choose_spec h.kernel_L1).1

theorem block_operator (hJ : 1 ≤ J) (u : Spectrum) (j : ℕ) :
    ‖block ρ j (cutSpectrum ρ J u)‖ ≤ h.smoothC * ‖block ρ j u‖ := by
  have hp : 0 < J := by linarith
  rw [h.block_cut hp]
  exact (h.lowPass_norm hp _).trans
    (mul_le_mul_of_nonneg_right ((Classical.choose_spec h.kernel_L1).2 J hJ) (norm_nonneg _))

theorem blockSize_cut (hJ : 1 ≤ J) (s : ℝ) (u : Spectrum) (j : ℕ) :
    blockSize ρ s (cutSpectrum ρ J u) j ≤ h.smoothC * blockSize ρ s u j := by
  rw [blockSize,blockSize,mul_left_comm h.smoothC]
  exact mul_le_mul_of_nonneg_left (h.block_operator hJ u j) (weight_pos _ _).le

theorem smooth_bound (hJ : 1 ≤ J) (hu : BesovBound ρ s u M) :
    ‖smoothApprox h s J u‖ ≤ h.smoothC * M := by
  apply little_of_bound
  rw [smooth_coeff h _ (by linarith : 0 < J)]
  exact fun j => (h.blockSize_cut hJ _ _ j).trans
    (mul_le_mul_of_nonneg_left (hu _) h.smoothC_pos.le)

theorem smooth_tail (hJ : 1 ≤ J) (hM : 0 ≤ M)
    (hu : ∀ j : ℕ, J/2 < (2:ℝ)^j → blockSize ρ s u j ≤ M) :
    BesovBound ρ s (u - cutSpectrum ρ J u) ((1+h.smoothC)*M) := by
  intro j
  rcases le_or_gt ((2:ℝ)^j) (J/2) with hj|hj
  · rw [blockSize,block_sub,h.block_fixed (by linarith : 0 < J) (by linarith),
      sub_self,norm_zero,mul_zero]
    have := h.smoothC_pos
    positivity
  rw [add_mul,one_mul]
  exact (blockSize_sub _ _ _ _ j).trans (add_le_add (hu _ hj)
    ((h.blockSize_cut hJ _ _ j).trans (mul_le_mul_of_nonneg_left (hu _ hj) h.smoothC_pos.le)))

theorem smooth_loss (hJ : 1 ≤ J) (hη : 0 < η) (hu : BesovBound ρ s u M) :
    BesovBound ρ (s-η) (u - cutSpectrum ρ J u) ((1+h.smoothC)*((2/J)^η*M)) := by
  have hM := hu.nonneg
  have hp : 0 < J := by linarith
  apply h.smooth_tail hJ (by positivity)
  intro j hj
  rw [blockSize_loss]
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) (by
    rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hp]; linarith) hη.le)
    (hu _) (blockSize_nonneg _ _ _ _) (by positivity)

end Cutoff
end Kawasaki
