import Kawasaki.Grid

/-! §5. Transport of the canonical weight under a permutation. Only the field
at the starting configuration needs to be small. -/
open Equiv Finset Real
noncomputable section
namespace Kawasaki
variable {I : Type*} [Fintype I]

def variation (σ τ : Config I) := ∑ x, |spin τ x - spin σ x|

@[simp] theorem variation_self (σ : Config I) : variation σ σ = 0 := by simp [variation]

theorem variation_tri (σ τ ρ : Config I) :
    variation σ ρ ≤ variation σ τ + variation τ ρ := by
  unfold variation
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [add_comm]
  exact abs_sub_le _ _ _

theorem variation_swap [DecidableEq I] (σ : Config I) (x y : I) :
    variation σ (exch x y σ) ≤ 4 := by
  have h (i : I) : |spin (exch x y σ) i - spin σ i| ≤
      (if i = x then 2 else 0) + (if i = y then 2 else 0) := by
    by_cases hx : i = x
    · subst i
      rw [if_pos rfl, spin_exch, Equiv.swap_apply_left]
      exact (spin_diff_le σ y x).trans (le_add_of_nonneg_right (by split <;> norm_num))
    by_cases hy : i = y
    · subst i
      simpa [hx] using spin_diff_le σ x y
    simp [hx, hy, swap_apply_of_ne_of_ne]
  exact (sum_le_sum fun i (_ : i ∈ univ) => h i).trans (by
    rw [sum_add_distrib]; simp; norm_num)

def permConfig (p : Perm I) : Perm (Config I) where
  toFun σ := σ ∘ p
  invFun σ := σ ∘ p.symm
  left_inv σ := by ext; simp
  right_inv σ := by ext; simp

theorem mag_perm (p : Perm I) (σ : Config I) : mag (σ ∘ p) = mag σ :=
  Equiv.sum_comp p (fun i => if σ i then (1 : ℤ) else -1)

namespace Kac
variable (k : Kac I) {B H D : ℝ}

theorem field_variation (hB : ∀ x y, k.K x y ≤ B) (σ τ : Config I) (x : I) :
    |k.field τ x - k.field σ x| ≤ B * variation σ τ := by
  unfold field apply variation
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [← mul_sub, abs_mul, abs_of_nonneg (k.nonneg x i)]
  exact mul_le_mul_of_nonneg_right (hB x i) (abs_nonneg _)

theorem energy_variation (hB : ∀ x y, k.K x y ≤ B) (hb : 0 ≤ B)
    (hh : 0 ≤ H) {σ τ : Config I} (hσ : ∀ x, |k.field σ x| ≤ H)
    (hd : variation σ τ ≤ D) :
    |k.energy τ - k.energy σ| ≤ D * (2 * H + B * D) / 2 := by
  have h : ∑ i, spin σ i * k.field τ i = ∑ i, spin τ i * k.field σ i :=
    k.apply_symm _ _
  have he : k.energy τ - k.energy σ =
      -(∑ i, (spin τ i - spin σ i) * (k.field τ i + k.field σ i)) / 2 := by
    simp only [energy, sub_mul, mul_add, sum_sub_distrib, sum_add_distrib, h]
    ring
  have hd' : 0 ≤ D := le_trans (sum_nonneg fun i _ => abs_nonneg _) hd
  rw [he, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hd (show 0 ≤ 2 * H + B * D by positivity)))
  rw [variation, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hdiff := (k.field_variation hB σ τ i).trans (mul_le_mul_of_nonneg_left hd hb)
  have hτ := abs_sub_le (k.field τ i) (k.field σ i) 0
  simp only [sub_zero] at hτ
  exact (abs_add_le _ _).trans (by linarith [hσ i])

variable [DecidableEq I]

/-- No ratio is taken at configurations of zero weight. -/
theorem gibbs_change (β : ℝ) (m : ℤ) {σ τ : Config I} (hm : mag τ = mag σ)
    {d : ℝ} (hd : |k.energy τ - k.energy σ| ≤ d) :
    k.gibbs β m σ ≤ exp (|β| * d) * k.gibbs β m τ := by
  unfold gibbs
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sum_nonneg fun i _ => k.weight_nonneg β m i)
  unfold weight
  rw [hm]
  split
  · rw [← exp_add, exp_le_exp]
    have hu := (le_abs_self (β * (k.energy τ - k.energy σ))).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg β) :
        |β * (k.energy τ - k.energy σ)| ≤ |β| * d)
    linarith
  · simp

def goodWeight (β : ℝ) (m : ℤ) (H : ℝ) (σ : Config I) : ℝ := by
  classical
  exact if ∀ x, |k.field σ x| ≤ H then k.gibbs β m σ else 0

theorem good_nonneg (β : ℝ) (m : ℤ) (H : ℝ) (σ : Config I) :
    0 ≤ k.goodWeight β m H σ := by
  unfold goodWeight; split
  · exact k.gibbs_nonneg _ _ _
  · exact le_rfl

theorem transport (β : ℝ) (m : ℤ) (hB : ∀ x y, k.K x y ≤ B) (hb : 0 ≤ B)
    (hh : 0 ≤ H) (p : Perm I) (hd : ∀ σ, variation σ (σ ∘ p) ≤ D)
    {f : Config I → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    (∑ σ, k.goodWeight β m H σ * f (σ ∘ p)) ≤
      exp (|β| * (D * (2 * H + B * D) / 2)) * ∑ σ, k.gibbs β m σ * f σ := by
  rw [← Equiv.sum_comp (permConfig p) (fun σ => k.gibbs β m σ * f σ), mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hf _)
  unfold goodWeight
  split
  · rename_i hσ
    exact k.gibbs_change β m (mag_perm p σ) (k.energy_variation hB hb hh hσ (hd σ))
  · exact mul_nonneg (exp_pos _).le (k.gibbs_nonneg _ _ _)

end Kac
end Kawasaki

