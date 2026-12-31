import Kawasaki.Grid

/-! §5, the nonnegative quadratic form of the accelerated generator. -/
open Finset Real
noncomputable section
namespace Kawasaki.Kac
variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]
  (k : Kac I) (β : ℝ) (m : ℤ) (e : B → I × I) (α : ℝ)

def form (g : Config I → ℝ) : ℝ :=
  -(∑ σ, k.gibbs β m σ * g σ * k.generator β e α g σ)

def edgeForm (g : Config I → ℝ) (x y : I) : ℝ :=
  ∑ σ, k.gibbs β m σ * k.rate β x y σ * (g (exch x y σ) - g σ)^2

theorem form_eq (g : Config I → ℝ) :
    k.form β m e α g = (∑ b, k.edgeForm β m g (e b).1 (e b).2) / (2 * α) := by
  simpa only [form, edgeForm, sq, mul_assoc] using k.dirichlet β m e α g g

theorem rate_pos (x y : I) (σ : Config I) : 0 < k.rate β x y σ := by
  unfold rate; positivity

theorem edgeForm_nonneg (g : Config I → ℝ) (x y : I) : 0 ≤ k.edgeForm β m g x y :=
  sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (k.gibbs_nonneg _ _ _) (k.rate_pos _ _ _ _).le) (sq_nonneg _)

theorem form_nonneg (hα : 0 ≤ α) (g : Config I → ℝ) : 0 ≤ k.form β m e α g := by
  rw [form_eq]
  exact div_nonneg (sum_nonneg fun _ _ => k.edgeForm_nonneg _ _ _ _ _) (by positivity)

theorem edge_le (g : Config I → ℝ) (x y : I) :
    (∑ σ, k.gibbs β m σ * (g (exch x y σ) - g σ)^2) ≤
      (1 + exp (4 * |β|)) * k.edgeForm β m g x y := by
  rw [edgeForm, mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [← mul_assoc, mul_left_comm (1 + _)]
  have h := (div_le_iff₀ (by positivity : 0 < 1 + exp (4 * |β|))).mp
    (k.rate_bounds β x y σ).1
  rw [mul_comm] at h
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (k.gibbs_nonneg _ _ _) h)
    (sq_nonneg _)

end Kawasaki.Kac

