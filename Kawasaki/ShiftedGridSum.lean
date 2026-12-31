import Kawasaki.KernelDecay
import Kawasaki.ShellSums

/-! A weighted kernel bound at any point of the torus. The nearest grid
point reduces the shifted sum to the unshifted square-shell estimate. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {N : ℕ} {ρ : Plane → ℝ} {θ J : ℝ}

theorem Cutoff.weighted_kernel (h : Cutoff ρ) (hθ : 0 ≤ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 1 ≤ J → ∀ v : Torus,
      ‖smoothKernel ρ J v‖ * (J*‖v‖)^θ ≤ C*J^2 / (1+J*‖v‖)^3 := by
  obtain ⟨C,hC,hb⟩ := h.kernel_decay (⌈θ⌉₊+3)
  refine ⟨C,hC,fun J hJ v => ?_⟩
  have hp : 0 < J := by linarith
  have hl : (J*‖v‖)^θ ≤ (1+J*‖v‖)^⌈θ⌉₊ := by
    apply (Real.rpow_le_rpow (by positivity)
      (le_add_of_nonneg_left zero_le_one) hθ).trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity))
      (Nat.le_ceil _)
  apply (mul_le_mul (hb J hJ v) hl (by positivity) (by positivity)).trans
  rw [pow_add]
  exact le_of_eq (by field_simp)

theorem shift_denominator (hJ : 0 < J) (ht : J * mesh N ≤ 1)
    {v : Torus} {x : Grid N} (hx : ‖v-gridPoint x‖ ≤ mesh N/2) (z : Grid N) :
    1+J*mesh N/2*freqLen (centered z) ≤ 2*(1+J*‖v-gridPoint (z+x)‖) := by
  have he := norm_sub_le (v-gridPoint x) (v-gridPoint (z+x))
  rw [sub_sub_sub_cancel_left, gridPoint_add, add_sub_cancel_right, ← gridPoint_add] at he
  have hc := mul_le_mul_of_nonneg_left ((gridPoint_len z).trans
    (he.trans (add_le_add hx le_rfl))) hJ.le
  linarith [mul_nonneg hJ.le (norm_nonneg (v-gridPoint (z+x)))]

theorem decay_shifted_grid (hJ : 0 < J) (ht : J * mesh N ≤ 1) (v : Torus) :
    mesh N^2 * ∑ y : Grid N, J^2 / (1+J*‖v-gridPoint y‖)^3 ≤ 264 := by
  have he := mesh_pos N
  obtain ⟨x,hx⟩ := nearest_grid N v
  let t := J*mesh N/2
  have ht' : 0 < t := by unfold t; positivity
  rw [← Equiv.sum_comp (Equiv.addRight x)
    (fun y => J^2 / (1+J*‖v-gridPoint y‖)^3)]
  have hb (z : Grid N) : J^2 / (1+J*‖v-gridPoint (z+x)‖)^3 ≤
      8*J^2 * (1/(1+t*freqLen (centered z))^3) := by
    have h0 := freqLen_nonneg (centered z)
    have hl := shift_denominator hJ ht hx z
    have hh := pow_le_pow_left₀ (show 0 ≤ 1+t*freqLen (centered z) by positivity) hl 3
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_pow] at hh
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg J)]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun z _ => hb z)) (sq_nonneg _)).trans
  rw [← mul_sum, sum_centered N (fun k => 1 / (1+t*freqLen k)^3)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (decay_sum N ht') (by positivity)) (sq_nonneg _))
  rw [show mesh N^2 * (8*J^2*(1+8/t^2)) = 8*(J*mesh N)^2+256 by
    unfold t; field_simp; ring]
  linarith [pow_le_one₀ (mul_nonneg hJ.le he.le) ht (n := 2)]

theorem Cutoff.shifted_sum (h : Cutoff ρ) (hθ : 0 ≤ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 1 ≤ J → ∀ N : ℕ, J*mesh N ≤ 1 → ∀ v : Torus,
      mesh N^2 * ∑ y : Grid N,
        ‖smoothKernel ρ J (v-gridPoint y)‖ * ‖v-gridPoint y‖ ^ θ ≤ C / J^θ := by
  obtain ⟨C,hC,hb⟩ := h.weighted_kernel hθ
  refine ⟨C*264,by positivity,?_⟩
  intro J hJ N ht v
  have hp : 0 < J := by linarith
  have hh (y : Grid N) :
      ‖smoothKernel ρ J (v-gridPoint y)‖ * ‖v-gridPoint y‖ ^ θ * J^θ ≤
        C * (J^2 / (1+J*‖v-gridPoint y‖)^3) := by
    rw [mul_assoc, mul_comm _ (J^θ), ← Real.mul_rpow hp.le (norm_nonneg _), ← mul_div_assoc]
    exact hb _ hJ _
  rw [le_div_iff₀ (by positivity), mul_assoc, sum_mul]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun y _ => hh y)
    (sq_nonneg _)).trans
  rw [← mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (decay_shifted_grid hp ht _) hC.le

end Kawasaki
