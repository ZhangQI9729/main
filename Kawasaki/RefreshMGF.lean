import Kawasaki.RefreshLaw

/-! Conditional exponential bound for a centered exchange. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}

theorem center_sq_le (f : Grid N → ℝ) : ∑ i, centerVec f i^2 ≤ ∑ i, f i^2 := by
  have he := weighted_pair_sq f (fun _ => 1)
  simp only [_root_.one_mul,pair_sq,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*Fintype.card (Grid N))
  linarith [sq_nonneg (∑ x, f x)]

theorem innovation_linear (K : Kac (Grid N)) (β t : ℝ)
    (σ τ : Config (Grid N)) (u : Grid N → ℝ) :
    ∑ i, innovation K β t σ τ i * u i =
      spinLinear u τ - spinLinear u σ - K.auxGenerator β t (spinLinear u) σ := by
  simp only [innovation,spinLinear,sub_mul,sum_sub_distrib]
  congr 1
  unfold Kac.auxGenerator
  simp only [mul_assoc,sum_mul,← mul_sum]
  rw [sum_comm (f := fun i x => ∑ y, _)]
  apply congrArg (t * ·)
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp only [← mul_sum,sub_mul,sum_sub_distrib,spinLinear]

theorem exp_taylor (x : ℝ) (hx : |x| ≤ 1) : exp x - 1 ≤ x+x^2 := by
  linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2]

theorem one_exp (K : Kac (Grid N)) (β : ℝ) (ht : 0 ≤ t) (σ : Config (Grid N))
    (F : Config (Grid N) → ℝ) (hf : ∀ x y, |F (exch x y σ) - F σ| ≤ 1) :
    one K β t σ (fun τ => exp (F τ-F σ)) ≤
      1+K.auxGenerator β t F σ+
        (K.auxGenerator β t (fun τ => F τ ^ 2) σ - 2*F σ*K.auxGenerator β t F σ) := by
  have hu (x y : Grid N) : K.auxRate β σ x y * (exp (F (exch x y σ)-F σ)-1) ≤
      K.auxRate β σ x y * (F (exch x y σ)-F σ)+
      (K.auxRate β σ x y * (F (exch x y σ)^2-F σ^2)-
      2*F σ*(K.auxRate β σ x y * (F (exch x y σ)-F σ))) := by
    apply (mul_le_mul_of_nonneg_left (exp_taylor _ (hf x y))
      (K.auxRate_nonneg β σ x y)).trans
    exact le_of_eq (by ring)
  have he := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => hu x y) ht
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at he
  rw [one,sub_self,exp_zero]
  simp only [Kac.auxGenerator,sub_self,exp_zero]
  linarith

def mgfCost : ℝ := 8/auxFloor
theorem mgfCost_pos : 0 < mgfCost := div_pos (by norm_num) auxFloor_pos

theorem conditional_exp (K : Kac (Grid N)) (hβ : |β| ≤ 2) (ht : 0 ≤ t)
    (hσ : |spinMean σ| ≤ 1/2) (u : Grid N → ℝ) (hu : ∀ i, |u i| ≤ 1/4) :
    one K β t σ (fun τ => exp (∑ i, innovation K β t σ τ i * u i)) ≤
      exp (mgfCost*t*∑ i, u i^2) := by
  have he := K.auxBracket_le σ u β t ht hβ hσ
  let F := spinLinear u
  let c := K.auxGenerator β t F σ
  have hh := one_exp K β ht σ F (fun x y =>
    (spin_jump_bound σ u hu x y).trans (by norm_num))
  rw [K.auxBracket_eq σ u β t] at hh
  have ha := mul_le_mul_of_nonneg_left (center_sq_le u) (mul_nonneg mgfCost_pos.le ht)
  have hl : one K β t σ (fun τ => exp (F τ-F σ)) ≤ exp (c+mgfCost*t*∑ i, u i^2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    change _ ≤ mgfCost*t*_ at he
    unfold c
    linarith
  simp only [innovation_linear,sub_eq_neg_add (spinLinear u _ - spinLinear u σ)
    (K.auxGenerator β t (spinLinear u) σ),exp_add,one_mul]
  apply (mul_le_mul_of_nonneg_left hl (exp_pos (-c)).le).trans
  rw [← exp_add,neg_add_cancel_left]

end Kawasaki.Refresh
