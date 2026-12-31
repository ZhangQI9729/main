import Kawasaki.GridNorm

/-! §2, e:restrictgrid. Restrict an arbitrary trigonometric polynomial
with spectrum inside the frequency square. No loss of regularity occurs. -/
open Finset Real
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki
variable {N : ℕ} {ρ : Plane → ℝ} {B s : ℝ} {u : Spectrum}

theorem grid_restrict_dft (N : ℕ) (u : Spectrum) (l : Grid N) :
    dft (fun x : Grid N => trigSum (freqBox N) u (gridPoint x)) l = u (centered l) := by
  have he (x : Grid N) : trigSum (freqBox N) u (gridPoint x) =
      ∑ k : Grid N, u (centered k) * mode k x := by
    rw [trigSum_eval,sum_index]
    exact sum_congr rfl fun k hk => by rw [centered_index (mem_freqBox.mp hk),charT_grid]
  have hc : (Fintype.card (Grid N) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [dft,rawFT,he,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,mode_orthogonal]
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,mul_div_cancel_right₀ _ hc]

theorem extension_grid_trig (hu : covers (freqBox N) u) :
    fourierT (extension (fun x : Grid N => trigSum (freqBox N) u (gridPoint x))) = u := by
  funext k
  rw [extension_coeff,grid_restrict_dft]
  split
  · rename_i hk; rw [centered_index (mem_freqBox.mp hk)]
  · rename_i hk; exact (hu k hk).symm

theorem grid_norm_le_extension (f : Grid N → ℂ) : ‖f‖ ≤ ‖extension f‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro x
  rw [← extension_restrict f x]
  exact (extension f).norm_coe_le_norm _

theorem Cutoff.grid_restrict_ext (h : Cutoff ρ) (f : Grid N → ℂ)
    (hf : BesovBound ρ s (fourierT (extension f)) B) :
    gridNorm ρ s f ≤ 6 * 64^|s| * B := by
  have hB := hf.nonneg
  apply gridNorm_le.mpr
  intro i hi
  apply (mul_le_mul_of_nonneg_left (grid_norm_le_extension _) (weight_pos _ _).le).trans
  rcases gridLevel_cases hi with hi|rfl
  · rw [h.gridBlock_ext hi]
    apply (hf _).trans
    exact le_mul_of_one_le_left hB (by
      have hl := one_le_rpow (by norm_num : (1:ℝ) ≤ 64) (abs_nonneg s)
      linarith)
  rw [h.extension_last]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (weight_pos _ _).le).trans
  rw [mul_sum]
  have he : (∑ _j ∈ Ico (gridTop N+1) (gridTop N+7), (64:ℝ)^|s| * B) = 6*64^|s| * B := by
    rw [sum_const, Nat.card_Ico,show gridTop N + 7 - (gridTop N+1) = 6 by omega,nsmul_eq_mul]
    push_cast; ring
  rw [← he]
  refine sum_le_sum fun j hj => ?_
  rw [mem_Ico] at hj
  apply (mul_le_mul_of_nonneg_right
    (nearby_weight s (i := gridTop N+1) (j := j) (by omega) (by omega)) (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf _) (by positivity)

theorem Cutoff.grid_restrict (h : Cutoff ρ) (hu : covers (freqBox N) u)
    (hb : BesovBound ρ s u B) :
    gridNorm ρ s (fun x : Grid N => trigSum (freqBox N) u (gridPoint x)) ≤ 6*64^|s| * B := by
  apply h.grid_restrict_ext
  rw [extension_grid_trig hu]
  exact hb

end Kawasaki
