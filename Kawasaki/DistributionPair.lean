import Kawasaki.Neighbours

/-! Fourier realization of distributional evaluation. The pairing is
complex bilinear, so the first coefficient is taken at -k. -/
open Finset Real
noncomputable section
namespace Kawasaki

def pairT (u w : Spectrum) := ∑' k, u (-k) * w k
def pairPart (ρ : Plane → ℝ) (u w : Spectrum) (k : Frequency) (j : ℕ) :=
  (band ρ j k:ℂ) * (u (-k) * w k)

variable {ρ : Plane → ℝ} {s M : ℝ} {u w : Spectrum}

theorem BesovBound.growth (hu : BesovBound ρ (-s) u M) (h : Cutoff ρ)
    (hs : 0 ≤ s) (k : Frequency) :
    ‖u k‖ ≤ 2 * (2^s * (1+freqLen k)^s * M) := by
  let S := {j ∈ range (modeLevel k+1) | band ρ j k ≠ 0}
  have he : ∑ j ∈ S, fourierT (block ρ j u) k = u k := by
    apply Eq.trans _ (h.coeff_recover u _ (modeLevel_covers k))
    apply sum_subset (filter_subset _ _)
    intro j hj hn
    have hz := not_ne_iff.mp fun ha => hn (mem_filter.mpr ⟨hj,ha⟩)
    simp [h.block_coeff,hz]
  have hk := freqLen_nonneg k
  have hM := hu.nonneg
  have ht (j : ℕ) (hj : j ∈ S) : ‖fourierT (block ρ j u) k‖ ≤ 2^s * (1+freqLen k)^s * M := by
    apply ((fourierT_le _ _).trans (hu.block_le j)).trans
    rw [neg_neg,weight_rpow,← Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (h.band_scale (mem_filter.mp hj).2) hs) hM
  rw [← he]
  apply ((norm_sum_le _ _).trans (sum_le_sum ht)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.band_card k _) (by positivity)

theorem BesovBound.pair_summable (hu : BesovBound ρ (-s) u M) (h : Cutoff ρ)
    (hs : 0 ≤ s) (hw : Rapid w) :
    Summable (fun k : Frequency => u (-k) * w k) := by
  apply Summable.of_norm
  apply ((hw.weighted s).mul_left (2*2^s*M)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  rw [norm_mul]
  have ht := hu.growth h hs (-k)
  rw [freqLen_neg] at ht
  apply (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans
  exact le_of_eq (by ring)

theorem Cutoff.parts_summable (h : Cutoff ρ) (hp : Summable (fun k => u (-k) * w k)) :
    Summable (Function.uncurry (pairPart ρ u w)) := by
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  have he (k : Frequency) : HasSum (fun j => ‖pairPart ρ u w k j‖) ‖u (-k)*w k‖ := by
    simpa only [pairPart,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (h.band_nonneg _ _),one_mul] using
      (h.band_sum_one k).mul_right ‖u (-k) * w k‖
  exact ⟨fun k => (he k).summable, hp.norm.congr fun k => (he k).tsum_eq.symm⟩

theorem Cutoff.pair_sum (h : Cutoff ρ) (hp : Summable (fun k => u (-k) * w k)) :
    HasSum (fun j => pairT u (fourierT (block ρ j w))) (pairT u w) := by
  have ht := h.parts_summable hp
  have he (k : Frequency) : ∑' j, pairPart ρ u w k j = u (-k) * w k := by
    simpa only [pairPart,Complex.ofReal_one,one_mul] using
      ((Complex.hasSum_ofReal.mpr (h.band_sum_one k)).mul_right (u (-k)*w k)).tsum_eq
  have hd (j : ℕ) : pairT u (fourierT (block ρ j w)) = ∑' k, pairPart ρ u w k j := by
    apply tsum_congr
    intro k
    rw [h.block_coeff,pairPart,mul_left_comm]
  simp_rw [hd]
  have ht' := ht.prod_symm
  rw [show pairT u w = ∑' k, ∑' j, pairPart ρ u w k j by simp_rw [he]; rfl,
    ← ht.tsum_comm]
  exact ht'.prod.hasSum

end Kawasaki
