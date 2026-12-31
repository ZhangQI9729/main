import Kawasaki.BracketDefect

/-! Second-order expansion with cubic jump error, uniform in the
lattice, at an arbitrary natural exponent. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}
variable {B D r : ℝ}
variable {x y : ℝ}

def pairs (p : ℕ) : ℝ := (p+2:ℝ)*(p+1)/2

theorem pairs_pos (p : ℕ) : 0 < pairs p := by unfold pairs; positivity

def powerTail (p : ℕ) (x y : ℝ) :=
  (x+y)^(p+2)-x^(p+2)-(p+2:ℝ)*x^(p+1)*y-pairs p*x^p*y^2

def tailCost : ℕ → ℝ
  | 0 => 0
  | p+1 => 2*tailCost p+pairs p

theorem tailCost_nonneg (p : ℕ) : 0 ≤ tailCost p := by
  induction p with
  | zero => exact le_rfl
  | succ p ih => rw [tailCost]; have := pairs_pos p; positivity

theorem powerTail_next (p : ℕ) (x y : ℝ) :
    powerTail (p+1) x y = (x+y)*powerTail p x y + pairs p*x^p*y^3 := by
  simp only [powerTail,pairs,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem powerTail_abs (hx : |x| ≤ R) (hr : 1 ≤ R) (hy : |y| ≤ 1) (p : ℕ) :
    |powerTail p x y| ≤ tailCost p*R^p*|y|^3 := by
  have hr' := zero_lt_one.trans_le hr
  induction p with
  | zero =>
    have he : powerTail 0 x y = 0 := by norm_num [powerTail,pairs]; ring
    simp [he,tailCost]
  | succ p ih =>
    rw [powerTail_next]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos (pairs_pos _)]
    have he := mul_le_mul ((abs_add_le x y).trans (by linarith : |x|+|y| ≤ 2*R)) ih
      (abs_nonneg _) (by positivity)
    have hp := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) hx p).trans
      (pow_le_pow_right₀ hr p.le_succ)) (pairs_pos p).le
    rw [tailCost,pow_succ R]
    rw [pow_succ R] at hp
    linarith [mul_le_mul_of_nonneg_right hp (pow_nonneg (abs_nonneg y) 3)]

theorem jump_tail (hx : |x| ≤ R) (hr : 1 ≤ R) (hy : |y| ≤ T) (ht : T ≤ 1) (p : ℕ) :
    |powerTail p x y| ≤ tailCost p*R^p*T*y^2 := by
  apply (powerTail_abs hx hr (hy.trans ht) p).trans
  rw [show |y|^3 = |y| * y^2 by rw [← sq_abs y]; ring, mul_assoc (tailCost p*R^p)]
  have := zero_lt_one.trans_le hr
  have := tailCost_nonneg p
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (sq_nonneg y)) (by positivity)

end Kawasaki.Auxiliary
