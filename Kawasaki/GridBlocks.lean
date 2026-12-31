import Kawasaki.GridLp
import Kawasaki.SmoothBounds

/-! §2. Grid blocks stop at floor(log₂((2N+1)/32)) and a final
high-frequency complement. The threshold N ≥ 16 is exactly the regime
in which the defining set for this floor contains a nonnegative integer. -/
open Finset Real
noncomputable section
namespace Kawasaki

def gridTop (N : ℕ) := Nat.log 2 ((2*N+1)/32)
def gridLevels (N : ℕ) := range (gridTop N + 2)

def gridBand (ρ : Plane → ℝ) (N j : ℕ) : Frequency → ℝ :=
  if j ≤ gridTop N then band ρ j else (fun _ => 1) - cutSymbol ρ (2^gridTop N)

def gridBlock {N : ℕ} (ρ : Plane → ℝ) (j : ℕ) (f : Grid N → ℂ) :=
  gridOp (gridBand ρ N j) f

variable {N j : ℕ} {ρ : Plane → ℝ}

theorem gridTop_upper (hN : 16 ≤ N) :
    32 * 2 ^ gridTop N ≤ 2*N + 1 := by
  have hm := Nat.pow_log_le_self 2 (by omega : (2*N+1)/32 ≠ 0)
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 32), mul_comm] at hm
  exact hm

theorem gridTop_lower (N : ℕ) :
    2*N+1 < 32 * 2^(gridTop N+1) := by
  have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((2*N+1)/32)
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 32),mul_comm _ 32] at hl
  exact hl

theorem gridTop_size (hN : 16 ≤ N) (hj : j ≤ gridTop N) :
    4 * (2:ℝ)^j ≤ N := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hu := gridTop_upper hN
  exact_mod_cast (show 4 * 2^j ≤ N by omega)

theorem gridTop_cut (hN : 16 ≤ N) (hj : j ≤ gridTop N) :
    2 * (2:ℝ)^j ≤ N := by linarith [gridTop_size hN hj, pow_pos (by norm_num : (0:ℝ) < 2) j]

theorem gridLevel_cases (hj : j ∈ gridLevels N) : j ≤ gridTop N ∨ j = gridTop N+1 := by
  rw [gridLevels,mem_range] at hj
  omega

theorem gridBand_last (ρ : Plane → ℝ) (N : ℕ) :
    gridBand ρ N (gridTop N+1) = (fun _ => 1) - cutSymbol ρ (2^gridTop N) :=
  if_neg (Nat.not_succ_le_self _)

theorem gridBand_sum (ρ : Plane → ℝ) (N : ℕ) (k : Frequency) :
    ∑ j ∈ gridLevels N, gridBand ρ N j k = 1 := by
  rw [gridLevels, sum_range_succ, gridBand_last]
  have he : ∑ j ∈ range (gridTop N+1), gridBand ρ N j k =
      ∑ j ∈ range (gridTop N+1), band ρ j k :=
    sum_congr rfl fun j hj => by
      rw [gridBand,if_pos (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [he,band_sum,Pi.sub_apply]
  ring

theorem gridBlock_sum (ρ : Plane → ℝ) (f : Grid N → ℂ) :
    ∑ j ∈ gridLevels N, gridBlock ρ j f = f := by
  funext x
  simp only [sum_apply,gridBlock,gridOp]
  rw [sum_comm]
  simp_rw [← sum_mul,← Complex.ofReal_sum,gridBand_sum,Complex.ofReal_one,one_mul]
  exact dft_inversion _ _

theorem gridBlock_last (ρ : Plane → ℝ) (f : Grid N → ℂ) :
    gridBlock ρ (gridTop N+1) f = f - gridOp (cutSymbol ρ (2^gridTop N)) f := by
  rw [gridBlock,gridBand_last, gridOp_sub, gridOp_one]

theorem Cutoff.grid_zero (h : Cutoff ρ) (N : ℕ) (hj : 1 ≤ j) :
    ∑ z, stencil N (gridBand ρ N j) z = 0 := by
  have he (J : ℝ) (hJ : 0 < J) : cutSymbol ρ J 0 = 1 :=
    h.one hJ (by rw [freqLen_zero]; exact hJ.le)
  rw [stencil_sum,gridBand]
  split
  · cases j with
    | zero => omega
    | succ n => simp only [band]; rw [he _ (by positivity),he _ (by positivity),sub_self,Complex.ofReal_zero]
  rw [Pi.sub_apply,he _ (by positivity),sub_self,Complex.ofReal_zero]

theorem Cutoff.gridBlock_ext (h : Cutoff ρ) (hj : j ≤ gridTop N) (f : Grid N → ℂ) :
    extension (gridBlock ρ j f) = block ρ j (fourierT (extension f)) := by
  rw [gridBlock,gridBand,if_pos hj, gridOp_extension,h.block_on (extension_covers f)]
  ext v
  rw [trigSum_eval,trigSum_eval]
  exact sum_congr rfl fun k hk => by rw [extension_coeff,if_pos hk]

end Kawasaki
