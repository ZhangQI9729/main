import Kawasaki.BlockOperator

/-! §2, e:interpgrid. Low levels use an exact reproducing cutoff. At
the upper edge a loss η>0 absorbs the logarithmic interpolation factor. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {N i j : ℕ} {η : ℝ}

theorem weight_loss_le (s : ℝ) (hη : 0 < η) (j : ℕ) :
    dyadicWeight (s-η) j ≤ dyadicWeight s j := by
  rw [weight_rpow,weight_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)

theorem high_weight_loss (hη : 0 < η) (hj : gridTop N < j) (s : ℝ) :
    dyadicWeight (s-η) j * (2*N+1:ℝ)^η ≤ 32^η * dyadicWeight s j := by
  have ht : (2*N+1:ℝ) ≤ 32*(2:ℝ)^j := by
    exact_mod_cast ((gridTop_lower N).le.trans
      (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by decide) hj)))
  apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht hη.le)
    (weight_pos _ _).le).trans
  rw [weight_rpow, weight_rpow, Real.mul_rpow (by norm_num) (by positivity), mul_left_comm,
    ← Real.rpow_add (by positivity),sub_add_cancel]

namespace Cutoff
variable (h : Cutoff ρ)
include h

theorem grid_reproduce (hj : j ≤ gridTop N) (f : Grid N → ℂ) :
    gridOp (cutSymbol ρ (2^(j+1))) (gridBlock ρ j f) = gridBlock ρ j f := by
  rw [gridBlock,gridOp_comp,gridBand,if_pos hj]
  have he : cutSymbol ρ (2^(j+1)) * band ρ j = band ρ j := by
    funext k
    rw [Pi.mul_apply]
    by_cases hk : band ρ j k = 0
    · simp [hk]
    rw [h.one (by positivity) (by rw [pow_succ']; exact le_of_not_ge (mt h.band_upper hk)),one_mul]
  rw [he]

theorem low_extension :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N → ∀ j ≤ gridTop N, ∀ f : Grid N → ℂ,
      ‖block ρ j (fourierT (extension f))‖ ≤ C * ‖gridBlock ρ j f‖ := by
  obtain ⟨C,hC,hb⟩ := h.grid_cutoff
  refine ⟨C,hC,fun N hN j hj f => ?_⟩
  have ht : 2 * (2:ℝ)^(j+1) ≤ N := by rw [pow_succ]; linarith [gridTop_size hN hj]
  have ha := (hb _ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) N ht).2.2 (gridBlock ρ j f)
    _ (norm_nonneg _) (norm_le_pi_norm _)
  rw [h.grid_reproduce hj,h.gridBlock_ext hj] at ha
  exact (ContinuousMap.norm_le _ (mul_nonneg hC.le (norm_nonneg _))).mpr ha

theorem high_extension_piece (hη : 0 < η) (hj : gridTop N < j) (hi : i ∈ gridLevels N)
    (hij : i ≤ j+6) (hji : j ≤ i+6) (s : ℝ) (f : Grid N → ℂ) :
    blockSize ρ (s-η) (fourierT (extension (gridBlock ρ i f))) j ≤
      2*h.smoothC*(4*(1+2/η))^2 * 32^η * 64^|s| * gridNorm ρ s f := by
  have hc := h.smoothC_pos
  have hb := extension_power hη (norm_nonneg (gridBlock ρ i f)) (norm_le_pi_norm _)
  apply (mul_le_mul_of_nonneg_left ((h.block_bound _ _).trans
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*h.smoothC))) (weight_pos (s-η) j).le).trans
  let A := 2*h.smoothC*(4*(1+2/η))^2
  calc
    _ = A * ((dyadicWeight (s-η) j * (2*N+1:ℝ)^η) * ‖gridBlock ρ i f‖) := by unfold A; ring
    _ ≤ A * ((32^η * dyadicWeight s j) * ‖gridBlock ρ i f‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (high_weight_loss hη hj s) (norm_nonneg _)) (by unfold A; positivity)
    _ = A * 32^η * (dyadicWeight s j * ‖gridBlock ρ i f‖) := by ring
    _ ≤ A * 32^η * (64^|s| * gridNorm ρ s f) := mul_le_mul_of_nonneg_left
      (gridBlock_scaled ρ s f hi hij hji) (by unfold A; positivity)
    _ = _ := by unfold A; ring

theorem grid_interpolate (s : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N → ∀ f : Grid N → ℂ,
      BesovBound ρ (s-η) (fourierT (extension f)) (C * gridNorm ρ s f) := by
  obtain ⟨C,hC,hb⟩ := h.low_extension
  let A := 2*h.smoothC*(4*(1+2/η))^2 * 32^η * 64^|s|
  have hA : 0 < A := by have := h.smoothC_pos; unfold A; positivity
  refine ⟨C+2*A,by positivity,fun N hN f j => ?_⟩
  have hn := gridNorm_nonneg ρ s f
  rcases le_or_gt j (gridTop N) with hj|hj
  · have hi : j ∈ gridLevels N := mem_range.mpr (by omega)
    unfold blockSize
    apply (mul_le_mul (weight_loss_le s hη j) (hb N hN j hj f)
      (norm_nonneg _) (weight_pos _ _).le).trans
    rw [mul_left_comm]
    exact mul_le_mul (by linarith) (gridNorm_bound _ _ _ hi)
      (mul_nonneg (weight_pos _ _).le (norm_nonneg _)) (by positivity)
  rcases le_or_gt j (gridTop N+6) with ht|ht
  · have h1 := h.high_extension_piece hη hj (i := gridTop N)
      (mem_range.mpr (by omega)) (by omega) ht s f
    have h2 := h.high_extension_piece hη hj (i := gridTop N+1)
      (mem_range.mpr (by omega)) (by omega) (by omega) s f
    rw [blockSize, h.high_blocks hj]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_pos _ _).le).trans
    rw [mul_add]
    apply (add_le_add h1 h2).trans
    change A*_+A*_ ≤ _
    linarith [mul_nonneg hC.le hn]
  rw [blockSize,h.block_above_grid ht,norm_zero,mul_zero]
  positivity

end Cutoff
end Kawasaki
