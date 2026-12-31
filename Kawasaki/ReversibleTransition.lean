import Kawasaki.Transition
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! §2. Symmetry passes from the generator to the whole transition
semigroup. We also record a linear bound on the probability of a change. -/
open Filter Finset MeasureTheory
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B : Type*} [Fintype S] [Fintype B] (J : JumpSystem S B) {μ : S → ℝ}

def Symmetric (p : S → ℝ) : Prop :=
  ∀ f g : S → ℝ, (∑ x, p x*f x*J.L g x) = ∑ x, p x*g x*J.L f x

variable {J}
theorem Symmetric.semigroup (h : J.Symmetric μ) (t : ℝ) (f g : S → ℝ) :
    (∑ x, μ x*f x*J.P t g x) = ∑ x, μ x*g x*J.P t f x := by
  let W (s : ℝ) := ∑ x, μ x * J.P s f x * J.P (t-s) g x
  have hw (s : ℝ) : HasDerivAt W 0 s := by
    have hh (x : S) : HasDerivAt (fun r => μ x*J.P r f x*J.P (t-r) g x)
        (μ x*J.P (t-s) g x*J.L (J.P s f) x -
         μ x*J.P s f x*J.L (J.P (t-s) g) x) s := by
      have ht : HasDerivAt (fun r => J.P (t-r) g x) (J.L (J.P (t-s) g) x * (-1)) s :=
        (J.P_deriv' g x (t-s)).comp s ((hasDerivAt_id' s).const_sub t)
      convert ((J.P_deriv' f x s).const_mul (μ x)).mul ht using 1
      ring
    have he := HasDerivAt.fun_sum (u := univ) (fun x _ => hh x)
    rw [sum_sub_distrib,h (J.P (t-s) g) (J.P s f),sub_self] at he
    exact he
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := 0)
    (fun x _ => hw x) (intervalIntegrable_const)
  simp only [intervalIntegral.integral_zero,W,sub_zero,sub_self,P_zero_apply] at he
  rw [sub_eq_zero.mp he.symm]
  exact sum_congr rfl fun x _ => by ring

theorem Symmetric.stationary (h : J.Symmetric μ) (t : ℝ) (f : S → ℝ) :
    (∑ x, μ x*J.P t f x) = ∑ x, μ x*f x := by
  simpa only [mul_one,P_const] using h.semigroup t (fun _ => 1) f

variable [DecidableEq S]

theorem Symmetric.balance (h : J.Symmetric μ) (t : ℝ) (x y : S) :
    μ x*J.transition t x y = μ y*J.transition t y x := by
  simpa [transition,point,mul_ite,ite_mul] using h.semigroup t (point x) (point y)

variable (J)

theorem L_point_le (y x : S) : |J.L (point y) x| ≤ J.ceiling := by
  rw [L_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (J.rate_sum x)
  apply sum_le_sum; intro b _
  rw [abs_mul,abs_of_nonneg (J.nonneg x b)]
  apply mul_le_of_le_one_right (J.nonneg _ _)
  unfold point
  split <;> split <;> norm_num

theorem transition_estimate {t : ℝ} (ht : 0 ≤ t) (x y : S) :
    |J.transition t x y - point y x| ≤ J.ceiling*t := by
  have h : ∀ s ∈ Set.uIoc 0 t, ‖J.P s (J.L (point y)) x‖ ≤ J.ceiling := by
    intro s hs
    rw [Set.uIoc_of_le ht] at hs
    rw [Real.norm_eq_abs]
    exact J.P_abs hs.1.le (J.L_point_le y) x
  have he := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [Real.norm_eq_abs,J.P_integral,P_zero_apply,sub_zero,abs_of_nonneg ht] at he
  exact he

theorem chance_of_change {t : ℝ} (ht : 0 ≤ t) (x : S) :
    1 - J.transition t x x ≤ J.ceiling*t := by
  have h := J.transition_estimate ht x x
  rw [show point x x = 1 by simp [point],abs_sub_comm] at h
  exact (le_abs_self _).trans h

end Kawasaki.JumpSystem
