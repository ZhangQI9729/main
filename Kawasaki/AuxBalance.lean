import Kawasaki.AuxProposal

/-! §3. Detailed balance for the Metropolis--Hastings correction,
including zero rates and configurations outside the fixed sector. -/
open Real Finset
noncomputable section
namespace Kawasaki

theorem exch_comm {I : Type*} [DecidableEq I] (x y : I) (σ : Config I) :
    exch y x σ = exch x y σ := by rw [exch,Equiv.swap_comm,exch]

namespace Kac
variable {I : Type*} [Fintype I] [DecidableEq I] (k : Kac I) (β : ℝ) (m : ℤ)
    (σ : Config I) (x y : I)

theorem gibbs_exch :
    k.gibbs β m σ * exp (-β*(k.energy (exch x y σ) - k.energy σ)) =
      k.gibbs β m (exch x y σ) := by
  unfold gibbs weight
  rw [mag_exch]
  split
  · rw [div_mul_eq_mul_div,← exp_add]
    ring_nf
  · simp

variable [Nonempty I]

def reverseProposal :=
  exp (-β*(k.energy (exch x y σ) - k.energy σ)) * k.proposal β (exch x y σ) y x

def auxRate := min (k.proposal β σ x y) (k.reverseProposal β σ x y)

def auxGenerator (Q : ℝ) (F : Config I → ℝ) (τ : Config I) :=
  Q * ∑ a, ∑ b, k.auxRate β τ a b * (F (exch a b τ) - F τ)

theorem auxRate_le : k.auxRate β σ x y ≤ k.proposal β σ x y := min_le_left _ _

theorem auxRate_nonneg : 0 ≤ k.auxRate β σ x y :=
  le_min (k.proposal_nonneg _ _ _ _) (mul_nonneg (exp_pos _).le (k.proposal_nonneg _ _ _ _))

theorem auxRate_bound (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) :
    k.auxRate β σ x y ≤ 1/(Fintype.card I*auxFloor) :=
  (k.auxRate_le β σ x y).trans (k.proposal_bound β σ hβ hσ x y)

omit [DecidableEq I] in
theorem proposal_zero (h : ¬(σ x = true ∧ σ y = false)) : k.proposal β σ x y = 0 := by
  cases hx : σ x <;> cases hy : σ y <;> simp_all [proposal,auxSend,auxRecv]

theorem auxRate_zero (h : ¬(σ x = true ∧ σ y = false)) : k.auxRate β σ x y = 0 :=
  le_antisymm ((k.auxRate_le β σ x y).trans_eq (k.proposal_zero β σ x y h))
    (k.auxRate_nonneg β σ x y)

omit [DecidableEq I] in
theorem proposal_pos (hx : σ x = true) (hy : σ y = false) : 0 < k.proposal β σ x y := by
  simp only [proposal,auxSend,auxRecv,hx,hy,Bool.false_eq_true,if_true,if_false]
  exact div_pos (mul_pos (k.auxProb_bounds β σ x (by norm_num)).1
    (k.auxProb_bounds β σ y (by norm_num)).1) (k.auxMass_pos β σ)

theorem reverseProposal_pos (hx : σ x = true) (hy : σ y = false) :
    0 < k.reverseProposal β σ x y := by
  exact mul_pos (exp_pos _) (k.proposal_pos β _ _ _ (by simp [exch,hx]) (by simp [exch,hy]))

theorem auxRate_pos (hx : σ x = true) (hy : σ y = false) : 0 < k.auxRate β σ x y :=
  lt_min (k.proposal_pos β σ x y hx hy) (k.reverseProposal_pos β σ x y hx hy)

theorem auxRate_min :
    k.gibbs β m σ * k.auxRate β σ x y =
      min (k.gibbs β m σ * k.proposal β σ x y)
        (k.gibbs β m (exch x y σ) * k.proposal β (exch x y σ) y x) := by
  rw [auxRate,mul_min_of_nonneg _ _ (k.gibbs_nonneg _ _ _),reverseProposal,
    ← mul_assoc,k.gibbs_exch]

theorem auxBalance :
    k.gibbs β m σ * k.auxRate β σ x y =
      k.gibbs β m (exch x y σ) * k.auxRate β (exch x y σ) y x := by
  rw [auxRate_min,auxRate_min,exch_comm x y (exch x y σ),exch_exch,min_comm]

theorem aux_reversible (Q : ℝ) (F G : Config I → ℝ) :
    (∑ τ, k.gibbs β m τ * F τ * k.auxGenerator β Q G τ) =
      ∑ τ, k.gibbs β m τ * G τ * k.auxGenerator β Q F τ := by
  have h (a b : I) :
      (∑ τ, k.gibbs β m τ * F τ * (Q*(k.auxRate β τ a b * G (exch a b τ)))) =
      (∑ τ, k.gibbs β m τ * G τ * (Q*(k.auxRate β τ b a * F (exch b a τ)))) := by
    refine (Equiv.sum_comp (swapCfg a b) _).symm.trans (sum_congr rfl ?_)
    intro τ _
    change k.gibbs β m (exch a b τ) * F (exch a b τ) *
      (Q*(k.auxRate β (exch a b τ) a b * G (exch a b (exch a b τ)))) = _
    rw [exch_exch,exch_comm a b τ]
    have hb := k.auxBalance β m τ b a
    rw [exch_comm a b τ] at hb
    linear_combination -F (exch a b τ) * Q * G τ * hb
  have rotate (f : Config I → I → I → ℝ) :
      (∑ τ, ∑ a, ∑ b, f τ a b) = ∑ a, ∑ b, ∑ τ, f τ a b := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [auxGenerator,mul_sum,mul_sub,sum_sub_distrib]
  congr 1
  · conv_lhs => rw [rotate]
    conv_rhs => rw [rotate,sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => h a b
  · apply sum_congr rfl; intro τ _
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    ring

theorem aux_invariant (Q : ℝ) (F : Config I → ℝ) :
    (∑ τ, k.gibbs β m τ * k.auxGenerator β Q F τ) = 0 := by
  simpa [auxGenerator] using k.aux_reversible β m Q (fun _ => 1) F

end Kac
end Kawasaki
