import Kawasaki.SmoothClosure

/-! Overlap identities for use on both sides of the duality pairing. -/
open Finset Real
noncomputable section
namespace Kawasaki

def neighbours (j : ℕ) := Icc (j-1) (j+1)

theorem mem_neighbours {i j : ℕ} : i ∈ neighbours j ↔ j ≤ i+1 ∧ i ≤ j+1 := by
  rw [neighbours,mem_Icc]; omega

theorem card_neighbours (j : ℕ) : (neighbours j).card ≤ 3 := by
  rw [neighbours,Nat.card_Icc]; omega

@[simp] theorem freqLen_neg (k : Frequency) : freqLen (-k) = freqLen k := by
  simp [freqLen]

variable {ρ : Plane → ℝ} {k : Frequency} {i j : ℕ}
namespace Cutoff
variable (h : Cutoff ρ)
include h

theorem cut_neg (J : ℝ) (k : Frequency) : cutSymbol ρ J (-k) = cutSymbol ρ J k := by
  apply le_antisymm <;> apply h.anti <;> simp only [sample_sq,freqLen_neg,le_rfl]

theorem band_neg (j : ℕ) (k : Frequency) : band ρ j (-k) = band ρ j k := by
  cases j <;> simp only [band,h.cut_neg]

theorem gridBand_neg (N j : ℕ) (k : Frequency) : gridBand ρ N j (-k) = gridBand ρ N j k := by
  unfold gridBand
  split <;> simp only [Pi.sub_apply,h.cut_neg,h.band_neg]

theorem band_near (hi : band ρ i k ≠ 0) (hj : band ρ j k ≠ 0) : j ≤ i+1 := by
  cases j with
  | zero => omega
  | succ j =>
    by_contra! hlt
    apply hi
    apply h.band_upper
    rw [← pow_succ']
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : i+1 ≤ j)).trans
      (le_of_not_ge (mt h.band_lower hj))

theorem band_sum_one (k : Frequency) : HasSum (fun j => band ρ j k) 1 := by
  have he := hasSum_sum_of_ne_finset_zero (s := range (modeLevel k+1))
    (L := SummationFilter.unconditional ℕ) (f := fun j => band ρ j k)
    (fun j hj => h.band_end (by rw [mem_range] at hj; omega))
  rwa [band_sum,h.one (by positivity) (modeLevel_covers k)] at he

theorem band_neighbours (hj : band ρ j k ≠ 0) :
    ∑ i ∈ neighbours j, band ρ i (-k) = 1 := by
  rw [← (h.band_sum_one (-k)).tsum_eq]
  symm
  apply tsum_eq_sum
  intro i hi
  rw [h.band_neg]
  exact not_ne_iff.mp fun hn => hi (mem_neighbours.mpr ⟨h.band_near hn hj,h.band_near hj hn⟩)

theorem band_card (k : Frequency) (S : Finset ℕ) :
    #{i ∈ S | band ρ i k ≠ 0} ≤ 2 := by
  apply card_at_most_two
  intro i hi j hj
  exact h.band_near (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem gridBand_neighbours {N : ℕ} (hj : j ∈ gridLevels N) (hk : gridBand ρ N j k ≠ 0) :
    ∑ i ∈ gridLevels N ∩ neighbours j, gridBand ρ N i (-k) = 1 := by
  simp only [h.gridBand_neg]
  rw [← gridBand_sum ρ N k]
  apply sum_subset inter_subset_left
  intro i hi hn
  exact not_ne_iff.mp fun ha => hn (mem_inter.mpr ⟨hi,mem_neighbours.mpr
    ⟨h.gridBand_near hi hj ha hk,h.gridBand_near hj hi hk ha⟩⟩)

end Cutoff
end Kawasaki
