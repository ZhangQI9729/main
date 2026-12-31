import Kawasaki.Transport

/-! §5, l:ibp. The distant-exchange identity, with the diagonal term removed. -/
open Finset Real
noncomputable section
namespace Kawasaki.Kac
variable {I : Type*} [Fintype I] (k : Kac I) (β : ℝ)

def therm (σ : Config I) (x : I) := tanh (β * k.field σ x)
def eta (σ : Config I) (x : I) := spin σ x - k.therm β σ x
def damp (σ : Config I) (x : I) := 1 - spin σ x * k.therm β σ x
def residualPair (x y : I) (σ : Config I) :=
  (spin σ x - spin σ y) * k.damp β σ x * k.damp β σ y

theorem eta_eq (σ : Config I) (x : I) :
    k.eta β σ x = spin σ x * k.damp β σ x := by
  unfold eta damp
  rw [mul_sub, mul_one, ← mul_assoc, ← sq, spin_sq, one_mul]

theorem residualPair_eq (x y : I) (σ : Config I) :
    k.residualPair β x y σ =
      k.eta β σ x * k.damp β σ y - k.damp β σ x * k.eta β σ y := by
  rw [eta_eq, eta_eq, residualPair]; ring

theorem damp_exp (σ : Config I) (x : I) :
    k.damp β σ x = exp (-(β * spin σ x * k.field σ x)) / cosh (β * k.field σ x) := by
  unfold damp therm
  rw [tanh_eq, cosh_eq]
  have hp := exp_pos (β * k.field σ x)
  have hn := exp_pos (-(β * k.field σ x))
  rcases spin_cases σ x with h|h <;> rw [h] <;> norm_num <;> field_simp <;> ring

theorem damp_eq (σ : Config I) (x : I) :
    k.damp β σ x = 2 / (1 + exp (2 * (β * spin σ x * k.field σ x))) := by
  rw [damp_exp, cosh_eq, two_mul, exp_add]
  have hp := exp_pos (β * k.field σ x)
  rcases spin_cases σ x with h|h <;> rw [h] <;> norm_num <;>
    simp only [exp_neg] <;> field_simp
  ring

def lower (β : ℝ) := 2 / (1 + exp (2 * |β|))

theorem lower_pos : 0 < lower β := by unfold lower; positivity

theorem damp_bounds (σ : Config I) (x : I) :
    lower β ≤ k.damp β σ x ∧ k.damp β σ x ≤ 2 := by
  rw [damp_eq]
  constructor
  · apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    apply add_le_add_right
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, spin_abs, mul_one]
    exact mul_le_of_le_one_right (abs_nonneg _) (k.field_bound σ x)
  · exact div_le_self (by norm_num) (le_add_of_nonneg_right (exp_pos _).le)

theorem damp_pos (σ : Config I) (x : I) : 0 < k.damp β σ x :=
  (lower_pos β).trans_le (k.damp_bounds β σ x).1

theorem residualPair_bound (x y : I) (σ : Config I) : |k.residualPair β x y σ| ≤ 8 := by
  rw [residualPair, abs_mul, abs_mul, abs_of_pos (k.damp_pos β σ x),
    abs_of_pos (k.damp_pos β σ y)]
  have h := mul_le_mul (spin_diff_le σ x y) (k.damp_bounds β σ x).2
    (k.damp_pos β σ x).le (by norm_num)
  exact (mul_le_mul h (k.damp_bounds β σ y).2 (k.damp_pos β σ y).le
    (by norm_num)).trans (by norm_num)

variable [DecidableEq I] (m : ℤ)

theorem distant_fields {x y : I} (hxy : k.K x y = 0) (σ : Config I) :
    k.field (exch x y σ) x = k.field σ x ∧ k.field (exch x y σ) y = k.field σ y := by
  have hx := k.field_exch x y x σ
  have hy := k.field_exch x y y σ
  rw [k.symm y x] at hy
  simp only [k.diag, hxy, sub_zero, mul_zero] at hx hy
  exact ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hy⟩

theorem distant_balance {x y : I} (hxy : k.K x y = 0) (σ : Config I) :
    k.gibbs β m (exch x y σ) * k.damp β (exch x y σ) x * k.damp β (exch x y σ) y =
    k.gibbs β m σ * k.damp β σ x * k.damp β σ y := by
  obtain ⟨hx,hy⟩ := k.distant_fields hxy σ
  have he := k.energy_exch x y σ
  rw [corrected, hxy, zero_mul, add_zero] at he
  simp only [gibbs, weight, mag_exch, damp_exp, hx, hy, spin_exch,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  split
  · rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
      ← exp_add, ← exp_add, ← exp_add, ← exp_add]
    congr 2
    linear_combination -β * he
  · simp

theorem residual_antisym {x y : I} (hxy : k.K x y = 0) (σ : Config I) :
    k.gibbs β m (exch x y σ) * k.residualPair β x y (exch x y σ) =
      -(k.gibbs β m σ * k.residualPair β x y σ) := by
  simp only [residualPair, spin_exch, Equiv.swap_apply_left, Equiv.swap_apply_right]
  linear_combination (spin σ y - spin σ x) * k.distant_balance β m hxy σ

theorem exchange_ibp {x y : I} (hxy : k.K x y = 0) (F : Config I → ℝ) :
    ∑ σ, k.gibbs β m σ * k.residualPair β x y σ * F σ =
      (∑ σ, k.gibbs β m σ * k.residualPair β x y σ * (F σ - F (exch x y σ))) / 2 := by
  let f (σ : Config I) := k.gibbs β m σ * k.residualPair β x y σ * F σ
  have h : ∑ σ, f (exch x y σ) = ∑ σ, f σ := Equiv.sum_comp (swapCfg x y) f
  change ∑ σ, f σ = _
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0), mul_two]
  conv_lhs => rhs; rw [← h]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  unfold f
  rw [residual_antisym _ _ _ hxy]
  ring

end Kawasaki.Kac

