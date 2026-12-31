import Kawasaki.TestBounds

/-! Grid orthogonality up to and including the last represented
frequency. Sums of two frequencies may leave the centered box. -/
open MeasureTheory Finset Real
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki
variable {N : ℕ} {k l : Frequency}

@[simp] theorem neg_inBox : InBox N (-k) ↔ InBox N k := by simp [InBox]

theorem grid_mean_no_alias (he : index N k = 0 ↔ k = 0) (z : ℂ) :
    mesh N ^ 2 * (∑ x : Grid N, torusWave k z (gridPoint x)) = if k = 0 then z.re else 0 := by
  simp only [torusWave,charT_grid,← Complex.re_sum,← mul_sum,mode_sum,he]
  split
  · simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,
      sub_zero,mesh_card]
    have := mesh_pos N
    field_simp
  · simp

theorem diff_no_alias (hk : InBox N k) (hl : InBox N l) :
    index N (k-l) = 0 ↔ k-l = 0 := by
  rw [sub_eq_add_neg,index_add,index_neg,← sub_eq_add_neg,← sub_eq_add_neg,
    sub_eq_zero,sub_eq_zero]
  exact ⟨index_injective hk hl,congrArg _⟩

theorem grid_wave_box (hk : InBox N k) (hl : InBox N l) (z w : ℂ) :
    gridPair (mesh N) (wave (index N k) z) (wave (index N l) w) = wavePair k l z w := by
  have h1 := diff_no_alias hk hl
  have h2 := diff_no_alias hk (neg_inBox.mpr hl)
  rw [sub_neg_eq_add] at h2
  have he (i : Frequency) (u : ℂ) (x : Grid N) :
      wave (index N i) u x = torusWave i u (gridPoint x) := by rw [wave,torusWave,charT_grid]
  simp only [gridPair,he,torusWave_prod,← sum_div,sum_add_distrib,← mul_div_assoc,mul_add,
    grid_mean_no_alias h1,grid_mean_no_alias h2,wavePair]

theorem wavePair_bound {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (k l : Frequency) :
    |wavePair k l z w| ≤ ((if k=l then 1 else 0) + (if k = -l then 1 else 0) : ℝ)/2 := by
  have h1 : |(z*conj w).re| ≤ 1 := (Complex.abs_re_le_norm _).trans
    (by rw [norm_mul,Complex.norm_conj]; exact mul_le_one₀ hz (norm_nonneg _) hw)
  have h2 : |(z*w).re| ≤ 1 := (Complex.abs_re_le_norm _).trans
    (by rw [norm_mul]; exact mul_le_one₀ hz (norm_nonneg _) hw)
  simp only [wavePair,sub_eq_zero,add_eq_zero_iff_eq_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (abs_add_le _ _).trans (add_le_add (by split <;> simp_all) (by split <;> simp_all))

theorem wavePair_column (s : Finset Frequency) {z : Spectrum}
    (hz : ∀ k ∈ s, ‖z k‖ ≤ 1) (hl : l ∈ s) :
    (∑ k ∈ s, |wavePair k l (z k) (z l)|) ≤ 1 := by
  refine (sum_le_sum fun k hk => wavePair_bound (hz k hk) (hz l hl) k l).trans ?_
  rw [← sum_div,sum_add_distrib]
  simp only [sum_ite_eq',if_pos hl]
  split <;> norm_num

namespace Kac

theorem smoothed_bound (K : Kac (Grid N)) (hk : K.TranslationInvariant)
    {s : Finset Frequency} (hs : s ⊆ freqBox N) {z : Spectrum} (hz : ∀ k ∈ s, ‖z k‖ ≤ 1) :
    K.smoothedPair s s z z ≤ ∑ k ∈ s, omega k := by
  rw [smoothedPair_eq _ hk,sum_comm]
  refine sum_le_sum fun l hl => ?_
  apply le_trans _ (mul_le_of_le_one_right (omega_nonneg l) (wavePair_column s hz hl))
  rw [mul_sum]
  apply sum_le_sum
  intro k hki
  rw [grid_wave_box (mem_freqBox.mp (hs hki)) (mem_freqBox.mp (hs hl))]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (omegaGrid_pos _ _)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (omegaGrid_pos _ _) (mul_le_one₀ (K.symbol_le _)
      (abs_nonneg _) (K.symbol_le _))).trans (omegaGrid_le _ _)) (abs_nonneg _)

end Kac
end Kawasaki
