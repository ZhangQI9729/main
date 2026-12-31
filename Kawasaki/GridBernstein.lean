import Kawasaki.GridSobolev

/-! §2, second assertion of e:gridsob. Prove the stronger bound on the
continuous extension of each grid block, including the last block. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {N j : ℕ} {ρ : Plane → ℝ}

theorem trigSum_le_sqrt (S : Finset Frequency) (u : Spectrum) (v : Torus) :
    ‖trigSum S u v‖ ≤ √(S.card:ℝ) * √(∑ k ∈ S, ‖u k‖^2) := by
  rw [trigSum_eval, ← Real.sqrt_mul (by positivity)]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, charT_abs, mul_one]
  exact Real.le_sqrt_of_sq_le sq_sum_le_card_mul_sum_sq

theorem extension_fourier (f : Grid N → ℂ) :
    extension f = trigSum (freqBox N) (fourierT (extension f)) := by
  ext v
  conv_lhs => rw [extension]
  rw [trigSum_eval,trigSum_eval]
  exact sum_congr rfl fun k hk => by rw [extension_coeff,if_pos hk]

theorem trigSum_of_covers {S T : Finset Frequency} {u : Spectrum}
    (hs : covers S u) (ht : covers T u) : trigSum S u = trigSum T u := by
  ext v
  rw [trigSum_eval,trigSum_eval]
  exact sum_congr_of_eq_on_inter (fun k _ hk => by simp [ht k hk])
    (fun k _ hk => by simp [hs k hk]) (fun _ _ _ => rfl)

theorem grid_bernstein_box {M : ℕ} (f : Grid N → ℂ)
    (hf : covers (freqBox M) (fourierT (extension f))) :
    ‖extension f‖ ≤ (2*(M:ℝ)+1) * √(gridL2Sq f) := by
  let S := freqBox M ∩ freqBox N
  have hs : covers S (fourierT (extension f)) := by
    intro k hk
    by_cases hm : k ∈ freqBox M
    · exact extension_covers f k (fun hn => hk (mem_inter.mpr ⟨hm,hn⟩))
    exact hf k hm
  have he := (extension_fourier f).trans (trigSum_of_covers (extension_covers f) hs)
  rw [he,gridL2_fourier]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro v
  apply (trigSum_le_sqrt _ _ _).trans
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · have ht := card_le_card (inter_subset_left (s₁ := freqBox M) (s₂ := freqBox N))
    rw [card_freqBox] at ht
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast ht⟩
  · apply Real.sqrt_le_sqrt
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show S ⊆ freqBox N from inter_subset_right)
      (fun _ _ _ => sq_nonneg _))
    exact sum_le_sum fun k hk => by rw [extension_coeff,if_pos (mem_inter.mp hk).2]

theorem Cutoff.gridBlock_covers (h : Cutoff ρ) (hj : j ∈ gridLevels N) (f : Grid N → ℂ) :
    covers (freqBox (32*2^j)) (fourierT (extension (gridBlock ρ j f))) := by
  intro k hk
  rw [gridBlock,gridOp_ext_coeff]
  by_cases hN : k ∈ freqBox N
  · have hz : gridBand ρ N j k = 0 := by
      by_contra hn
      exact hk (mem_freqBox.mpr (inBox_of_freqLen (by
        push_cast; exact h.gridBand_extent hN hj hn)))
    simp [hz]
  rw [extension_covers f _ hN,mul_zero]

theorem Cutoff.grid_bernstein_ext (h : Cutoff ρ) (hj : j ∈ gridLevels N) (f : Grid N → ℂ) :
    ‖extension (gridBlock ρ j f)‖ ≤ 65*(2:ℝ)^j * √(gridL2Sq (gridBlock ρ j f)) := by
  apply (grid_bernstein_box _ (h.gridBlock_covers hj f)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)]

theorem Cutoff.grid_bernstein (h : Cutoff ρ) (hj : j ∈ gridLevels N)
    (f : Grid N → ℂ) (x : Grid N) :
    ‖gridBlock ρ j f x‖ ≤ 65*(2:ℝ)^j * √(gridL2Sq (gridBlock ρ j f)) := by
  rw [← extension_restrict (gridBlock ρ j f) x]
  exact ((extension _).norm_coe_le_norm _).trans (h.grid_bernstein_ext hj f)

end Kawasaki
