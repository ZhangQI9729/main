import Kawasaki.FrequencyBoxes

/-! The logarithmic lattice Green sum and a summable profile at the interaction
scale. The latter telescopes in the shell index. -/
open Finset Real
noncomputable section
namespace Kawasaki

theorem green_sum (N : ℕ) :
    ∑ k ∈ freqBox N, (freqLen k ^ 2)⁻¹ ≤ 8*(1+|log (mesh N)|) := by
  have hb := sum_shells_le N (fun k => (freqLen k ^ 2)⁻¹)
    (fun j => (((j:ℝ)+1)^2)⁻¹) (by
      intro j k hk
      exact (inv_le_inv₀ (pow_pos (lt_of_lt_of_le (by positivity)
        (freqLen_shell hk)) 2) (by positivity)).mpr
          (pow_le_pow_left₀ (by positivity) (freqLen_shell hk) 2))
  dsimp only at hb
  rw [freqLen_zero, zero_pow (by decide : 2 ≠ 0), inv_zero, zero_add] at hb
  have he : ∑ j ∈ range N, 8*((j:ℝ)+1)*(((j:ℝ)+1)^2)⁻¹ = 8*(harmonic N : ℝ) := by
    rw [harmonic, Rat.cast_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    push_cast; field_simp
  rw [he] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ((harmonic_le_one_add_log N).trans ?_)
    (by norm_num))
  apply add_le_add le_rfl
  by_cases h : N = 0
  · simp [h, mesh]
  have hn : (0:ℝ) < N := by positivity
  rw [mesh, Real.log_inv, abs_neg]
  exact (Real.log_le_log hn (by linarith : (N:ℝ) ≤ 2*N+1)).trans (le_abs_self _)

theorem shell_fraction {t : ℝ} (ht : 0 < t) (j : ℕ) :
    8*((j:ℝ)+1) * (1/(1+t*((j:ℝ)+1))^3) ≤
    8/t^2 * (1/(1+t*j) - 1/(1+t*((j:ℝ)+1))) := by
  have ha : 0 < 1+t*j := by positivity
  have hb : 0 < 1+t*((j:ℝ)+1) := by positivity
  rw [div_sub_div _ _ ha.ne' hb.ne', one_mul, mul_one,
    show 1+t*((j:ℝ)+1)-(1+t*j)=t by ring]
  field_simp
  nlinarith [mul_nonneg ht.le (show 0 ≤ t*((j:ℝ)+1) by positivity)]

theorem decay_sum (N : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ k ∈ freqBox N, 1/(1+t*freqLen k)^3 ≤ 1 + 8/t^2 := by
  have hb := sum_shells_le N (fun k => 1/(1+t*freqLen k)^3)
    (fun j => 1/(1+t*((j:ℝ)+1))^3) (by
      intro j k hk
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity)
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (freqLen_shell hk) ht.le)) 3))
  dsimp only at hb
  rw [freqLen_zero, mul_zero, add_zero, one_pow, div_one] at hb
  apply hb.trans
  apply add_le_add le_rfl
  let f (j : ℕ) := 1/(1+t*j)
  calc
    _ ≤ ∑ j ∈ range N, 8/t^2 * (f j - f (j+1)) := by
      refine sum_le_sum fun j _ => ?_
      simpa only [f, Nat.cast_add, Nat.cast_one] using shell_fraction ht j
    _ = 8/t^2 * (f 0 - f N) := by rw [← mul_sum, sum_range_sub']
    _ ≤ 8/t^2 := by
      apply mul_le_of_le_one_right (by positivity)
      simpa [f] using sub_le_self (f 0) (show 0 ≤ f N by unfold f; positivity)

end Kawasaki
