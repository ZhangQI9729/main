import Kawasaki.FourierSymbols
import Mathlib.Data.ZMod.ValMinAbs

/-! Centered representatives of the odd torus, including the lower grid symbol bound. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {N : ℕ}

def centered (x : Grid N) : Frequency := (x.1.valMinAbs, x.2.valMinAbs)
def InBox (N : ℕ) (k : Frequency) : Prop := k.1.natAbs ≤ N ∧ k.2.natAbs ≤ N

theorem centered_mem (x : Grid N) : InBox N (centered x) := by
  have h : (2*N+1)/2 = N := by omega
  exact ⟨(ZMod.natAbs_valMinAbs_le x.1).trans_eq h,
    (ZMod.natAbs_valMinAbs_le x.2).trans_eq h⟩

@[simp] theorem centered_cast (x : Grid N) : index N (centered x) = x := by
  simp [index, centered, ZMod.coe_valMinAbs]

theorem valMinAbs_int {i : ℤ} (hi : i.natAbs ≤ N) :
    ((i : ZMod (2*N+1))).valMinAbs = i := by
  rw [ZMod.valMinAbs_spec]
  exact ⟨rfl, by constructor <;> push_cast <;> omega⟩

theorem centered_index {k : Frequency} (h : InBox N k) : centered (index N k) = k := by
  exact Prod.ext (valMinAbs_int h.1) (valMinAbs_int h.2)

theorem index_injective {k l : Frequency} (hk : InBox N k) (hl : InBox N l)
    (h : index N k = index N l) : k = l := by
  rw [← centered_index hk, ← centered_index hl, h]

@[simp] theorem centered_neg (x : Grid N) : centered (-x) = -centered x := by
  exact Prod.ext (ZMod.valMinAbs_neg_of_ne_half (by omega : 2*x.1.val ≠ 2*N+1))
    (ZMod.valMinAbs_neg_of_ne_half (by omega : 2*x.2.val ≠ 2*N+1))

@[simp] theorem index_add (k l : Frequency) : index N (k+l) = index N k + index N l := by
  ext <;> simp [index]

@[simp] theorem index_neg (k : Frequency) : index N (-k) = -index N k := by
  ext <;> simp [index]

theorem mode_re (k : Frequency) (x : Grid N) :
    (mode (index N k) x).re =
      cos (2 * π * mesh N * ((k.1:ℝ)*(centered x).1 + (k.2:ℝ)*(centered x).2)) := by
  conv_lhs => rw [← centered_cast x, mode_formula]
  rw [← Complex.exp_ofReal_mul_I_re]
  congr 2
  unfold mesh
  push_cast
  ring

theorem omega_nonneg (k : Frequency) : 0 ≤ omega k := sum_nonneg fun _ _ => by positivity

theorem frequency_half {k : Frequency} (h : InBox N k) (j : Fin 2) :
    |angle k j * mesh N| ≤ π / 2 := by
  have he := mesh_pos N
  have h1 : (coord k j).natAbs ≤ N := by unfold coord; split; exact h.1; exact h.2
  have h2 : |((coord k j : ℤ) : ℝ)| ≤ (N:ℝ) := by
    exact_mod_cast (show |coord k j| ≤ (N:ℤ) by rw [Int.abs_eq_natAbs]; exact_mod_cast h1)
  rw [angle, abs_mul, abs_mul, abs_of_pos pi_pos, abs_of_pos he, mesh]
  field_simp
  linarith

theorem omegaGrid_lower {k : Frequency} (h : InBox N k) :
    (2/π)^2 * omega k ≤ omegaGrid N k := by
  have he := mesh_pos N
  rw [omegaGrid, le_div_iff₀ (sq_pos_of_pos he), omega, mul_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hl := pow_le_pow_left₀ (by positivity) (mul_abs_le_abs_sin (frequency_half h i)) 2
  rw [mul_pow, sq_abs, sq_abs, mul_pow] at hl
  linarith

theorem mode_diff_lower {k : Frequency} (h : InBox N k) (i : Fin 2) :
    4 * mesh N * |(coord k i:ℝ)| ≤ ‖mode (index N k) (axes N i) - 1‖ := by
  have he := mesh_pos N
  have hl := mul_abs_le_abs_sin (frequency_half h i)
  have hh : 2 * mesh N * |(coord k i:ℝ)| ≤ |sin (angle k i * mesh N)| := by
    apply le_trans _ hl
    rw [abs_mul, angle, abs_mul, abs_of_pos pi_pos, abs_of_pos he]
    exact le_of_eq (by field_simp)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, mode_norm,
    Complex.normSq_one, map_one, mul_one, mode_axis_re]
  have hsq := pow_le_pow_left₀ (by positivity) hh 2
  rw [sq_abs] at hsq
  linarith

end Kawasaki

