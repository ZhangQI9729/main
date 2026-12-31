import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Wick polynomials, §2. We use their recurrence, so no Gaussian chaos
or probabilistic hypotheses are present in the translation rule. -/
open Finset
noncomputable section
namespace Kawasaki

def H : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, z, _ => z
  | n + 2, z, c => z * H (n + 1) z c - (n + 1 : ℝ) * c * H n z c

@[simp] theorem H_zero (z c : ℝ) : H 0 z c = 1 := rfl
@[simp] theorem H_one (z c : ℝ) : H 1 z c = z := rfl

theorem H_succ (n : ℕ) (z c : ℝ) :
    H (n+1) z c = z * H n z c - n * c * H (n-1) z c := by
  cases n with
  | zero => simp
  | succ n => simp [H]

theorem H_two (z c : ℝ) : H 2 z c = z^2 - c := by
  simp [H,sq]

theorem H_three (z c : ℝ) : H 3 z c = z^3 - 3*c*z := by
  norm_num [H]; ring

theorem H_four (z c : ℝ) : H 4 z c = z^4 - 6*c*z^2 + 3*c^2 := by
  norm_num [H]; ring

theorem H_deriv (n : ℕ) (z c : ℝ) :
    HasDerivAt (fun w => H n w c) ((n : ℝ) * H (n-1) z c) z := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using hasDerivAt_const z (1:ℝ)
  | one => simpa using hasDerivAt_id' z
  | more n hn hn' =>
    have he := ((hasDerivAt_id' z).fun_mul hn').fun_sub (hn.const_mul ((n + 1 : ℝ) * c))
    convert he using 1
    · simp only [show n+2-1=n+1 by omega, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      rw [H_succ]
      ring

private def shiftSum (m : ℕ) (x y c : ℝ) :=
  ∑ i ∈ range (m+1), (m.choose i : ℝ) * x^(m-i) * H i y c

private theorem shift_deriv (m : ℕ) (x y c : ℝ) :
    HasDerivAt (fun w => shiftSum (m+1) w y c) ((m + 1 : ℝ) * shiftSum m x y c) x := by
  have ht (i : ℕ) :=
    ((hasDerivAt_pow (m+1-i) x).const_mul ((m+1).choose i : ℝ)).mul_const (H i y c)
  have hh := HasDerivAt.fun_sum (u := range (m+1+1)) (fun i _ => ht i)
  convert hh using 1
  unfold shiftSum
  rw [sum_range_succ (n := m+1)]
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have hc : (m.choose i : ℝ) * (m + 1 : ℝ) =
      ((m+1).choose i : ℝ) * ((m+1-i : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_succ_eq m i
  rw [show m+1-i-1 = m-i by omega]
  linear_combination x ^ (m-i) * H i y c * hc

private theorem shift_zero (m : ℕ) (y c : ℝ) : shiftSum m 0 y c = H m y c := by
  unfold shiftSum
  rw [sum_eq_single m]
  · simp
  · intro i hi him
    have h : m - i ≠ 0 := by simp only [mem_range] at hi; omega
    simp [zero_pow h]
  · simp

theorem H_shift (m : ℕ) (x y c : ℝ) :
    H m (x+y) c = ∑ i ∈ range (m+1), (m.choose i : ℝ) * x^(m-i) * H i y c := by
  change H m (x+y) c = shiftSum m x y c
  induction m generalizing x with
  | zero => simp [shiftSum]
  | succ m ih =>
    let f (z : ℝ) := H (m+1) (z+y) c - shiftSum (m+1) z y c
    have hf (z) : HasDerivAt f 0 z := by
      have h := (H_deriv (m+1) (z+y) c).comp z ((hasDerivAt_id' z).add_const y)
      have hh := h.fun_sub (shift_deriv m z y c)
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one, ih, sub_self] at hh
      exact hh
    have he := is_const_of_deriv_eq_zero (fun z => (hf z).differentiableAt)
      (fun z => (hf z).deriv) x 0
    simpa only [f, zero_add, shift_zero, sub_self, sub_eq_zero] using he

theorem H_variance (z c d : ℝ) :
    H 2 z c - H 2 z d = d - c ∧ H 3 z c - H 3 z d = 3 * (d-c) * z := by
  simp only [H_two, H_three]
  constructor <;> ring

theorem H_cubic_shift (x y c : ℝ) :
    H 3 (x+y) c = x^3 + 3*x^2*y + 3*x*H 2 y c + H 3 y c := by
  rw [H_three, H_three, H_two]
  ring

theorem H_quartic_lower (x c : ℝ) : -6*c^2 ≤ H 4 x c := by
  rw [H_four]
  linarith [sq_nonneg (x^2 - 3*c)]

end Kawasaki
