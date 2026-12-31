import Kawasaki.AuxLog

/-! §3. The correction to the spin drift is centered and O(1/n).
The summation uses both row and column masses of the actual kernel. -/
open Real Finset
noncomputable section
namespace Kawasaki

def rateCost := logCost/auxFloor
theorem rateCost_pos : 0 < rateCost := div_pos logCost_pos auxFloor_pos

namespace Kac
variable {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (k : Kac I) (β : ℝ) (σ : Config I)

def loss (x y : I) := k.proposal β σ x y - k.auxRate β σ x y

theorem loss_nonneg (x y : I) : 0 ≤ k.loss β σ x y := sub_nonneg.mpr (k.auxRate_le β σ x y)

theorem loss_bound (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) (x y : I) :
    k.loss β σ x y ≤ rateCost/Fintype.card I*(k.K x y + 1/Fintype.card I) := by
  have hn : (0:ℝ) < Fintype.card I := by positivity
  by_cases h : σ x = true ∧ σ y = false
  · apply (min_log_loss (k.proposal_pos β σ x y h.1 h.2)
      (k.reverseProposal_pos β σ x y h.1 h.2)).trans
    apply (mul_le_mul (k.proposal_bound β σ hβ hσ x y)
      (k.proposal_log_bound β σ x y hβ hσ h.1 h.2) (abs_nonneg _)
      (div_nonneg zero_le_one (mul_pos hn auxFloor_pos).le)).trans
    unfold rateCost
    exact le_of_eq (by ring)
  · rw [loss,k.proposal_zero β σ x y h,k.auxRate_zero β σ x y h,sub_self]
    exact mul_nonneg (div_nonneg rateCost_pos.le hn.le)
      (add_nonneg (k.nonneg _ _) (by positivity))

theorem loss_rows (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) (x : I) :
    ∑ y, k.loss β σ x y ≤ 2*rateCost/Fintype.card I := by
  apply (sum_le_sum fun y _ => k.loss_bound β σ hβ hσ x y).trans
  rw [← mul_sum,sum_add_distrib,k.mass,sum_const,card_univ,nsmul_eq_mul,
    mul_one_div_cancel (by positivity : (Fintype.card I:ℝ) ≠ 0)]
  exact le_of_eq (by ring)

theorem loss_cols (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) (y : I) :
    ∑ x, k.loss β σ x y ≤ 2*rateCost/Fintype.card I := by
  apply (sum_le_sum fun x _ => k.loss_bound β σ hβ hσ x y).trans
  simp_rw [k.symm _ y]
  rw [← mul_sum,sum_add_distrib,k.mass,sum_const,card_univ,nsmul_eq_mul,
    mul_one_div_cancel (by positivity : (Fintype.card I:ℝ) ≠ 0)]
  exact le_of_eq (by ring)

def auxError (z : I) := 2*((∑ y, k.loss β σ z y)-(∑ x, k.loss β σ x z))

theorem auxError_sum : ∑ z, k.auxError β σ z = 0 := by
  unfold auxError
  rw [← mul_sum,sum_sub_distrib,sum_comm,sub_self,mul_zero]

theorem auxError_bound (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) (z : I) :
    |k.auxError β σ z| ≤ 4*rateCost/Fintype.card I := by
  have hl := k.loss_cols β σ hβ hσ z
  have hr := k.loss_rows β σ hβ hσ z
  have hx : 0 ≤ ∑ x, k.loss β σ x z := sum_nonneg fun x _ => k.loss_nonneg _ _ x z
  have hy : 0 ≤ ∑ y, k.loss β σ z y := sum_nonneg fun y _ => k.loss_nonneg _ _ z y
  unfold auxError
  rw [show 4*rateCost/(Fintype.card I:ℝ) = 2*(2*rateCost/Fintype.card I) by ring]
  apply abs_le.mpr
  constructor <;> linarith

theorem aux_spin_jump (x y z : I) :
    k.auxRate β σ x y * (spin (exch x y σ) z - spin σ z) =
      (if y = z then 2 * k.auxRate β σ x y else 0) -
      (if x = z then 2 * k.auxRate β σ x y else 0) := by
  by_cases h : σ x = true ∧ σ y = false
  · have hu : x ≠ y := by intro e; rw [e,h.2] at h; simp at h
    by_cases hx : x = z
    · subst z
      simp [hu.symm,exch,spin,h.1,h.2]
      ring
    by_cases hy : y = z
    · subst z
      simp [hu,exch,spin,h.1,h.2]
      ring
    · simp [hx,hy,Equiv.swap_apply_of_ne_of_ne (Ne.symm hx) (Ne.symm hy)]
  · simp [k.auxRate_zero β σ x y h]

theorem auxGenerator_spin (hσ : |spinMean σ| < 1) (Q : ℝ) (z : I) :
    k.auxGenerator β Q (fun τ => spin τ z) σ =
      Q*(k.auxTarget β σ z - spin σ z + k.auxError β σ z) := by
  simp only [auxGenerator,aux_spin_jump,sum_sub_distrib]
  simp only [sum_ite_eq',sum_ite_irrel,mem_univ,if_true,sum_const_zero,← mul_sum]
  unfold auxError loss
  rw [sum_sub_distrib,sum_sub_distrib,k.proposal_rows β σ hσ,k.proposal_cols β σ hσ]
  have h := k.auxSend_sub β σ z
  linear_combination -2*Q*h

theorem accelerated_error (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2)
    {δ : ℝ} (hδ : 0 < δ) (z : I) :
    Fintype.card I * δ^2 * |k.auxError β σ z| / δ ≤ 4*rateCost*δ := by
  have h := k.auxError_bound β σ hβ hσ z
  rw [le_div_iff₀ (by positivity)] at h
  rw [div_le_iff₀ hδ]
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg δ)]

end Kac
end Kawasaki
