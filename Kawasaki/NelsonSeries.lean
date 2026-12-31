import Kawasaki.EnergyTail

/-! A summable upper bound for the expected cost of passing a
polynomially growing sequence of truncation levels. -/
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
noncomputable section
namespace Kawasaki.Nelson
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B C : ℝ} {V : Ω → ℝ} {U W : ℕ → Ω → ℝ}

def order (n : ℕ) := (n+1)^2
def cap (C : ℝ) (n : ℕ) := C * (order n:ℝ)
def error (B : ℝ) (n : ℕ) :=
  (B * (order n:ℝ)^2 * ((3:ℝ)/4)^n)^(2*order n)
def cost (B C : ℝ) (n : ℕ) := exp (cap C (n+1)) * error B n

theorem order_pos (n : ℕ) : 0 < order n := by unfold order; positivity
theorem order_cast (n : ℕ) : (order n:ℝ) = ((n:ℝ)+1)^2 := by simp [order]
theorem error_nonneg (B : ℝ) (n : ℕ) : 0 ≤ error B n :=
  (even_two_mul _).pow_nonneg _

theorem cost_nonneg (B C : ℝ) (n : ℕ) : 0 ≤ cost B C n :=
  mul_nonneg (exp_pos _).le (error_nonneg _ _)

theorem cost_limit (hB : 0 < B) (hC : 0 < C) :
    ∀ᶠ n in atTop, cost B C n ≤ exp (-(n:ℝ)) := by
  have he := (Wick.polynomial_geometric 4 (by norm_num : 0 < (3:ℝ)/4)
    (by norm_num)).const_mul B
  rw [mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds (exp_pos (-4*C-1)))] with n hn
  have hi : B * (order n:ℝ)^2 * ((3:ℝ)/4)^n ≤ exp (-4*C-1) := by
    rw [order_cast,← pow_mul,mul_assoc]; exact hn
  unfold cost error
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi (2*order n))
    (exp_pos (cap C (n+1))).le).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp,cap,Nat.cast_mul,Nat.cast_ofNat,order_cast,order_cast]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) n,
    mul_nonneg hC.le (sq_nonneg (n:ℝ)),mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) n)]

theorem cost_sum (hB : 0 < B) (hC : 0 < C) : Summable (cost B C) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (cost_limit hB hC)
  rw [← summable_nat_add_iff N]
  exact ((summable_nat_add_iff N).mpr Real.summable_exp_neg_nat).of_nonneg_of_le
    (fun _ => cost_nonneg _ _ _) fun n => hN _ (Nat.le_add_left _ _)

theorem cap_top (hC : 0 < C) : Tendsto (cap C) atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ => C*n)
  · intro n
    rw [cap,order_cast]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hC.le
  exact tendsto_natCast_atTop_atTop.const_mul_atTop hC

end Kawasaki.Nelson
