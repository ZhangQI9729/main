import Kawasaki.BlockMoment
import Mathlib.Algebra.Order.Chebyshev

/-! §2, l:gridsob. At every frequency, the grid partition of unity
has at most two nonzero entries, also at the upper edge. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {k : Frequency} {N i j : ℕ}

theorem card_at_most_two {S : Finset ℕ}
    (h : ∀ i ∈ S, ∀ j ∈ S, j ≤ i+1) : S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl|hn
  · simp
  have hs : S ⊆ Icc (S.min' hn) (S.min' hn+1) := fun j hj =>
    mem_Icc.mpr ⟨S.min'_le j hj,h _ (S.min'_mem hn) _ hj⟩
  apply (card_le_card hs).trans
  rw [Nat.card_Icc]; omega

namespace Cutoff
variable (h : Cutoff ρ)
include h

theorem cut_le_one (J : ℝ) (k : Frequency) : cutSymbol ρ J k ≤ 1 := by
  rw [← h.inside 0 (by norm_num)]
  apply h.anti
  simp only [Prod.fst_zero,Prod.snd_zero]
  linarith [sq_nonneg (samplePoint J⁻¹ k).1,sq_nonneg (samplePoint J⁻¹ k).2]

theorem cut_mono {I J : ℝ} (hi : 0 < I) (hij : I ≤ J) (k : Frequency) :
    cutSymbol ρ I k ≤ cutSymbol ρ J k := by
  apply h.anti
  rw [sample_sq,sample_sq]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.mpr (hi.le.trans hij)) (inv_anti₀ hi hij) _) (sq_nonneg _)

theorem band_nonneg (j : ℕ) (k : Frequency) : 0 ≤ band ρ j k := by
  cases j with
  | zero => exact h.nonneg _
  | succ j =>
    simp only [band]
    exact sub_nonneg.mpr (h.cut_mono (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ j)) _)

theorem band_le_one (j : ℕ) (k : Frequency) : band ρ j k ≤ 1 := by
  cases j with
  | zero => exact h.cut_le_one _ _
  | succ j =>
    simp only [band]
    exact (sub_le_self _ (h.nonneg _)).trans (h.cut_le_one _ _)

theorem gridBand_unit (N j : ℕ) (k : Frequency) :
    0 ≤ gridBand ρ N j k ∧ gridBand ρ N j k ≤ 1 := by
  rw [gridBand]
  split
  · exact ⟨h.band_nonneg _ _, h.band_le_one _ _⟩
  rw [Pi.sub_apply]
  exact ⟨sub_nonneg.mpr (h.cut_le_one _ _),sub_le_self _ (h.nonneg _)⟩

theorem gridBand_lower (hj : j+1 ∈ gridLevels N) (hn : gridBand ρ N (j+1) k ≠ 0) :
    (2:ℝ)^j < freqLen k := by
  by_contra! hk
  apply hn
  rcases gridLevel_cases hj with hl|hl
  · rw [gridBand,if_pos hl,h.band_lower hk]
  have he : j = gridTop N := by omega
  subst j
  rw [gridBand_last,Pi.sub_apply,h.one (by positivity) hk,sub_self]

theorem gridBand_extent (hk : k ∈ freqBox N) (hj : j ∈ gridLevels N)
    (hn : gridBand ρ N j k ≠ 0) : freqLen k ≤ 32*(2:ℝ)^j := by
  rcases gridLevel_cases hj with hj|rfl
  · rw [gridBand,if_pos hj] at hn
    have ht := lt_of_not_ge (mt h.band_upper hn)
    linarith [pow_pos (by norm_num : (0:ℝ) < 2) j]
  exact (freqLen_box (mem_freqBox.mp hk)).trans (by
    have ht := gridTop_lower N
    exact_mod_cast (show 2*N ≤ 32*2^(gridTop N+1) by omega))

theorem gridBand_near (hi : i ∈ gridLevels N) (hj : j ∈ gridLevels N)
    (ha : gridBand ρ N i k ≠ 0) (hb : gridBand ρ N j k ≠ 0) : j ≤ i+1 := by
  by_contra! hlt
  cases j with
  | zero => omega
  | succ j =>
    have hle : i ≤ gridTop N := by
      rw [gridLevels,mem_range] at hi hj; omega
    rw [gridBand,if_pos hle] at ha
    apply ha
    apply h.band_upper
    rw [← pow_succ']
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : i+1 ≤ j)).trans
      (h.gridBand_lower hj hb).le

theorem gridBand_overlap (N : ℕ) (k : Frequency) :
    #{j ∈ gridLevels N | gridBand ρ N j k ≠ 0} ≤ 2 := by
  apply card_at_most_two
  intro i hi j hj
  exact h.gridBand_near (mem_filter.mp hi).1 (mem_filter.mp hj).1
    (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem gridBand_square (N : ℕ) (k : Frequency) :
    1 ≤ 2 * ∑ j ∈ gridLevels N, gridBand ρ N j k ^ 2 ∧
    ∑ j ∈ gridLevels N, gridBand ρ N j k ^ 2 ≤ 1 := by
  let S := {j ∈ gridLevels N | gridBand ρ N j k ≠ 0}
  have he : ∑ j ∈ S, gridBand ρ N j k = 1 := by
    rw [← gridBand_sum ρ N k]
    apply sum_subset (filter_subset _ _)
    intro j hj hn
    exact not_ne_iff.mp fun ha => hn (mem_filter.mpr ⟨hj,ha⟩)
  constructor
  · have ht := sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => gridBand ρ N j k)
    rw [he,one_pow] at ht
    apply ht.trans
    exact mul_le_mul (by exact_mod_cast h.gridBand_overlap N k)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  rw [← gridBand_sum ρ N k]
  exact sum_le_sum fun j _ => by
    obtain ⟨hl,hu⟩ := h.gridBand_unit N j k
    nlinarith

end Cutoff
end Kawasaki
