import Kawasaki.ContinuousSobolev

/-! The second inequality in e:cminusH is a geometric sum. This proof
works for any pair of real exponents, not just negative ones. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {s t M : ℝ} {u : Spectrum}

theorem weight_add (s t : ℝ) (j : ℕ) :
    dyadicWeight (s+t) j = dyadicWeight s j * dyadicWeight t j := by
  rw [dyadicWeight,dyadicWeight,dyadicWeight,Real.rpow_add (by norm_num : (0:ℝ) < 2),mul_pow]

theorem weight_sq (s : ℝ) (j : ℕ) : dyadicWeight (2*s) j = (dyadicWeight s j)^2 := by
  rw [two_mul,weight_add,sq]

theorem weight_summable (ht : t < 0) : Summable (dyadicWeight t) :=
  summable_geometric_of_lt_one (by positivity : 0 ≤ (2:ℝ)^t)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ht)

theorem BesovBound.blockTerm_le (hu : BesovBound ρ t u M) (s : ℝ) (j : ℕ) :
    blockTerm ρ s u j ≤ dyadicWeight (2*(s-t)) j * M^2 := by
  have ha := (torusL2Sq_le (block ρ j u)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hu.block_le j) 2)
  apply (mul_le_mul_of_nonneg_left ha (weight_pos (2*s) _).le).trans
  rw [mul_pow,← mul_assoc,← weight_sq,← weight_add,show 2*s + 2*(-t) = 2*(s-t) by ring]

theorem BesovBound.block_sum (hu : BesovBound ρ t u M) (hst : s < t) :
    Summable (blockTerm ρ s u) ∧
    ∑' j, blockTerm ρ s u j ≤ M^2 * ∑' j, dyadicWeight (2*(s-t)) j := by
  have ht := (weight_summable (show 2*(s-t)<0 by linarith)).mul_right (M^2)
  have hs := ht.of_nonneg_of_le (blockTerm_nonneg _ _ _) (hu.blockTerm_le s)
  exact ⟨hs,(hs.tsum_le_tsum (hu.blockTerm_le s) ht).trans_eq
    ((tsum_mul_right).trans (mul_comm _ _))⟩

def sobCost (s t : ℝ) := 2*sobConstant^|s| * ∑' j, dyadicWeight (2*(s-t)) j

theorem sobCost_nonneg (s t : ℝ) : 0 ≤ sobCost s t := by
  have hc := sobConstant_pos
  exact mul_nonneg (by positivity) (tsum_nonneg fun _ => (weight_pos _ _).le)

theorem BesovBound.sobolev (hu : BesovBound ρ t u M) (h : Cutoff ρ) (hst : s < t) :
    Summable (sobTerm s u) ∧ ∑' k, sobTerm s u k ≤ sobCost s t * M^2 := by
  obtain ⟨hb,ht⟩ := hu.block_sum hst
  obtain ⟨hs,he⟩ := h.sob_estimate hb
  have hc := sobConstant_pos
  refine ⟨hs, he.trans ?_⟩
  rw [sobCost,mul_assoc (2*sobConstant^|s|),mul_comm (∑' _, _)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end Kawasaki
