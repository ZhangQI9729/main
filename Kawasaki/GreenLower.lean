import Kawasaki.ShellSums
import Kawasaki.Dyadic

/-! A matching logarithmic lower bound for the two-dimensional Green sum. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {J N : ℕ}

theorem green_lower (N : ℕ) :
    2*log ((N:ℝ)+1) ≤ ∑ k ∈ freqBox N, (freqLen k ^ 2)⁻¹ := by
  have h := log_add_one_le_harmonic N
  push_cast at h
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [harmonic,Rat.cast_sum,mul_sum,sum_shells]
  simp only [freqLen_zero,zero_pow (by decide : 2 ≠ 0),inv_zero,zero_add]
  refine sum_le_sum fun j _ => ?_
  have he : ∑ _ ∈ freqShell j, ((2*((j:ℝ)+1))^2)⁻¹ =
      2 * (((j:ℝ)+1)⁻¹) := by
    rw [sum_const,card_shell,nsmul_eq_mul]
    push_cast
    field_simp
    ring
  push_cast
  rw [← he]
  apply sum_le_sum
  intro k hk
  have ht := freqLen_box (mem_freqBox.mp (mem_sdiff.mp hk).1)
  push_cast at ht
  exact (inv_le_inv₀ (by positivity) (pow_pos (lt_of_lt_of_le (by positivity)
    (freqLen_shell hk)) 2)).mpr (pow_le_pow_left₀ (freqLen_nonneg _) ht 2)

theorem green_lower_half (hJ : 0 < J) :
    log (J:ℝ) ≤ ∑ k ∈ freqBox (J/2), (freqLen k ^ 2)⁻¹ := by
  apply le_trans _ (green_lower _)
  have hb : (J:ℝ) ≤ 2*(↑(J/2:ℕ):ℝ)+1 := by exact_mod_cast (show J ≤ 2*(J/2)+1 by omega)
  have h := log_le_log (by positivity : (0:ℝ) < J)
    (show (J:ℝ) ≤ ((↑(J/2:ℕ):ℝ)+1)^2 by nlinarith)
  simpa only [log_pow,Nat.cast_ofNat] using h

end Kawasaki

