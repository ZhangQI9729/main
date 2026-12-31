import Kawasaki.RenormalizedForce

/-! Two-point inequalities for e:frac, e:trans5 and e:lead.
A symmetric factorization avoids differentiating at the origin. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}

def signedPower (n : ℕ) (x : ℝ) := x*|x|^n

theorem signed_even (n : ℕ) (x : ℝ) : signedPower (2*n) x = x^(2*n+1) := by
  rw [signedPower,pow_succ',pow_mul,pow_mul,sq_abs]

theorem signed_lower (n : ℕ) (x y : ℝ) :
    (max |x| |y|)^n * (x-y)^2 ≤ 2 * ((signedPower n x-signedPower n y)*(x-y)) := by
  have h : 0 ≤ (x^2-y^2)*(|x|^n-|y|^n) := by
    rcases le_total |y| |x| with he|he
    · exact mul_nonneg (sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (abs_nonneg _) he 2))
        (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) he _))
    exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (by simpa using pow_le_pow_left₀ (abs_nonneg _) he 2))
      (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) he _))
  have hm : (max |x| |y|)^n ≤ |x|^n+|y|^n := by
    rcases max_choice |x| |y| with h'|h' <;> rw [h'] <;> simp
  unfold signedPower
  linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (x-y))]

theorem signed_upper (n : ℕ) (x y : ℝ) :
    |signedPower n x-signedPower n y| ≤ (n+1:ℝ) * (max |x| |y|)^n * |x-y| := by
  let M := max |x| |y|
  have hm : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have hh : |x| * |(|x|^n-|y|^n)| ≤ (n:ℝ)*M^n*|x-y| := by
    by_cases hn : n = 0
    · simp [hn]
    have he : |(|x|^n-|y|^n)| ≤ |x-y| * n*M^(n-1) := by
      apply (abs_pow_sub_pow_le (a := |x|) (b := |y|) (n := n)).trans
      rw [abs_abs,abs_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (abs_abs_sub_abs_le _ _) (by positivity)) (by change 0 ≤ M^(n-1); positivity)
    apply (mul_le_mul (le_max_left |x| |y|) he (abs_nonneg _) hm).trans
    rw [show M^n = M*M^(n-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega)]]
    unfold M; exact le_of_eq (by ring)
  have hk := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    (le_max_right |x| |y|) n) (abs_nonneg (x-y))
  rw [signedPower,signedPower,show x*|x|^n-y*|y|^n =
    x*(|x|^n-|y|^n)+(x-y)*|y|^n by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ |y|^n)]
  unfold M at hh
  linarith

theorem signed_square (n : ℕ) (x y : ℝ) :
    (signedPower n x-signedPower n y)^2 ≤
      2*(n+1:ℝ)^2*((x^(2*n+1)-y^(2*n+1))*(x-y)) := by
  have he := signed_lower (2*n) x y
  rw [signed_even,signed_even,pow_mul'] at he
  have ht := pow_le_pow_left₀ (abs_nonneg _) (signed_upper n x y) 2
  rw [sq_abs,mul_pow,mul_pow,sq_abs] at ht
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg (n+1:ℝ))]

theorem span_pow (n : ℕ) (x y : ℝ) :
    |x-y|^n ≤ 2^n * (max |x| |y|)^n := by
  rw [← mul_pow,two_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add (le_max_left _ _) (le_max_right _ _))) _

theorem signed_inverse (n : ℕ) (x y : ℝ) :
    |x-y|^(2*n+2) ≤ (2^n*2)^2*(signedPower n x - signedPower n y)^2 := by
  by_cases h : x = y
  · simp [h]
  have ht : (max |x| |y|)^n * |x-y| ≤ 2 * |signedPower n x-signedPower n y| := by
    apply le_of_mul_le_mul_right _ (abs_pos.mpr (sub_ne_zero.mpr h))
    rw [mul_assoc,← sq,sq_abs,mul_assoc,← abs_mul]
    exact (signed_lower n x y).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hl := mul_le_mul_of_nonneg_right (span_pow n x y) (abs_nonneg (x-y))
  rw [mul_assoc] at hl
  have he := hl.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [← pow_succ,← mul_assoc] at he
  have hg := pow_le_pow_left₀ (by positivity) he 2
  rw [← pow_mul,show (n+1)*2 = 2*n+2 by omega,mul_pow,sq_abs] at hg
  exact hg

end Kawasaki.Auxiliary
