import Kawasaki.GridFading
import Kawasaki.Neighbours

/-! A change of dyadic partition with a constant depending only on the target partition. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
variable {ρ τ : Plane → ℝ} {s M : ℝ} {i j : ℕ} {k : Frequency}

namespace Cutoff
variable (H : Cutoff ρ) (G : Cutoff τ)
include H G

theorem mixed_near (hi : band ρ i k ≠ 0) (hj : band τ j k ≠ 0) : j ≤ i+1 := by
  cases j with
  | zero => omega
  | succ j =>
    by_contra! hlt
    apply hi
    apply H.band_upper
    rw [← pow_succ']
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : i+1 ≤ j)).trans
      (le_of_not_ge (mt G.band_lower hj))

theorem mixed_partition (hi : band ρ i k ≠ 0) :
    ∑ j ∈ neighbours i, band τ j k = 1 := by
  rw [← (G.band_sum_one k).tsum_eq]
  symm
  apply tsum_eq_sum
  intro j hj
  exact not_ne_iff.mp fun h => hj (mem_neighbours.mpr ⟨G.mixed_near H h hi,H.mixed_near G hi h⟩)

theorem mixed_blocks (u : Spectrum) (i : ℕ) :
    block ρ i u = ∑ j ∈ neighbours i, block ρ i (fourierT (block τ j u)) := by
  ext v
  simp only [ContinuousMap.sum_apply,block,trigSum_eval]
  rw [sum_comm (s := neighbours i)]
  refine sum_congr rfl fun k _ => ?_
  change _ = ∑ j ∈ neighbours i, (band ρ i k:ℂ) * fourierT (block τ j u) k * _
  simp_rw [G.block_coeff]
  rw [← sum_mul,← mul_sum,← sum_mul,← Complex.ofReal_sum]
  by_cases h : band ρ i k = 0
  · simp [h]
  simp [H.mixed_partition G h]

theorem compare_bound {u : Spectrum} (h : BesovBound τ s u M) :
    BesovBound ρ s u (3 * (64^|s| * (2*H.smoothC)) * M) := by
  have := H.smoothC_pos
  have := h.nonneg
  intro i
  rw [blockSize,H.mixed_blocks G]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_pos _ _).le).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ _j ∈ neighbours i, (64^|s| * (2*H.smoothC)) * M := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨h₁,h₂⟩ := mem_neighbours.mp hj
      apply (mul_le_mul (nearby_weight s (i:=i) (j:=j) (by omega) (by omega))
        (H.block_bound i _) (norm_nonneg _) (by have := weight_pos s j; positivity)).trans
      convert mul_le_mul_of_nonneg_left (h j) (by positivity : 0 ≤ 64^|s| * (2*H.smoothC)) using 1
      unfold blockSize
      ring
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      gcongr
      exact_mod_cast card_neighbours i

theorem compare_grid {N : ℕ} (s : ℝ) (f : Grid N → ℝ) :
    Auxiliary.gn ρ s f ≤ 6*64^|s| * (3 * (64^|s| * (2*H.smoothC))) * ‖extendField G s f‖ := by
  rw [mul_assoc (6*64^|s|)]
  apply H.grid_restrict_ext
  apply H.compare_bound G
  have he := (little_norm_le G s (norm_nonneg (extendField G s f))).mp le_rfl
  rwa [extendField_fourier] at he

end Cutoff

end Kawasaki

