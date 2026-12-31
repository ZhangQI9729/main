import Kawasaki.SignedPower

/-! Scalar coercivity and convolution error in the even energy test. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}

theorem even_repr (hp : Even p) (hp' : 2 ≤ p) : ∃ n : ℕ, p = 2*n+2 := by
  obtain ⟨j,hj⟩ := hp
  exact ⟨j-1,by omega⟩

theorem power_lower (hp : Even p) (hp' : 2 ≤ p) (x y : ℝ) :
    (max |x| |y|)^(p-2) * (x-y)^2 ≤ 2 * ((x^(p-1)-y^(p-1))*(x-y)) := by
  obtain ⟨n,rfl⟩ := even_repr hp hp'
  simpa only [Nat.add_sub_cancel,show 2*n+2-1 = 2*n+1 by omega,signed_even] using
    signed_lower (2*n) x y

theorem power_coercive (hp : Even p) (hp' : 2 ≤ p) (x y : ℝ) :
    0 ≤ (x^(p-1)-y^(p-1))*(x-y) := by
  have hu := power_lower hp hp' x y
  have hx : 0 ≤ max |x| |y| := le_max_of_le_left (abs_nonneg _)
  linarith [mul_nonneg (pow_nonneg hx (p-2)) (sq_nonneg (x-y))]

theorem cubic_coercive (hp : Even p) (hp' : 2 ≤ p) (x y : ℝ) :
    |x-y|^(p+2) ≤ (2^p*4) * ((x^(p-1)-y^(p-1))*(x^3-y^3)) := by
  by_cases ht : x = y
  · rw [ht,sub_self,abs_zero,zero_pow (by omega),sub_self,zero_mul,mul_zero]
  let M := max |x| |y|
  have hm : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))
  have he := mul_le_mul (power_lower hp hp' x y)
    (power_lower (by decide : Even 4) (by decide) x y)
    (by change 0 ≤ M^2 * _; positivity) (mul_nonneg (by norm_num) (power_coercive hp hp' x y))
  have hb : M^p * ((x-y)^2)^2 ≤ 4*((x^(p-1)-y^(p-1))*(x^3-y^3)) * (x-y)^2 := by
    rw [mul_mul_mul_comm (M^(p-2)),← pow_add,Nat.sub_add_cancel hp',← sq] at he
    norm_num only [Nat.reduceSub] at he
    convert he using 1
    ring
  rw [pow_add,sq_abs,mul_assoc,← sq]
  apply (mul_le_mul_of_nonneg_right (span_pow p x y) (sq_nonneg _)).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2^p)).trans_eq (by ring)

theorem power_slope (hp : Even p) (hp' : 2 ≤ p) {x y : ℝ}
    (hx : |x| ≤ T) (hy : |y| ≤ T) :
    (x^(p-1)-y^(p-1))^2 ≤ ((p:ℝ)*T^(p-2))*((x^(p-1)-y^(p-1))*(x-y)) := by
  have ht := (abs_nonneg _).trans hx
  have hu : |x^(p-1)-y^(p-1)| ≤ ((p:ℝ)*T^(p-2))*|x-y| := by
    apply (abs_pow_sub_pow_le (a := x) (b := y) (n := p-1)).trans
    rw [show p-1-1 = p-2 by omega,mul_comm _ |x-y|,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast Nat.sub_le p 1)
      (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le hx hy) _)
      (by positivity) (by positivity)) (abs_nonneg _)
  apply le_trans (b := |x^(p-1)-y^(p-1)| * |x^(p-1)-y^(p-1)|)
  · rw [← sq,sq_abs]
  apply (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans
  rw [mul_left_comm,← abs_mul,abs_of_nonneg (power_coercive hp hp' x y)]

theorem error_young {x a d L : ℝ} (hQ : 0 < Q) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (ha : a^2 ≤ L*d) :
    |a*x| ≤ Q/2*d + L*x^2/(2*Q) := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*Q by positivity)
  rw [mul_add,mul_div_cancel₀ _ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,mul_pow]
  linarith [sq_nonneg (Q^2*d-L*x^2),
    mul_le_mul_of_nonneg_right ha (show 0 ≤ Q^2*x^2 by positivity)]

end Kawasaki.Auxiliary
