import Kawasaki.MixedWeights

/-! A common summation argument for the two block decompositions. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {s t C K : ℝ} {E : Type*} [NormedAddCommGroup E]

theorem ProductRule.estimate (r : ProductRule s t C) (l : ℕ) (F : ℕ × ℕ → E) (hK : 0 ≤ K)
    (hb : ∀ p, F p ≠ 0 → Interacts p.1 p.2 l ∧
      ‖F p‖ ≤ K * (dyadicWeight (-s) p.1 * dyadicWeight (-t) p.2)) :
    Summable (fun p => ‖F p‖) ∧
    (∑' p, ‖F p‖) ≤ K * (C * dyadicWeight (-t) l) := by
  obtain ⟨b,hb0,hs,ht,hm⟩ := r.majorant l
  have h (p) : ‖F p‖ ≤ K * b p := by
    by_cases hz : F p = 0
    · rw [hz,norm_zero]; exact mul_nonneg hK (hb0 _)
    obtain ⟨ha,he⟩ := hb p hz
    exact he.trans (mul_le_mul_of_nonneg_left (hm _ _ ha) hK)
  have hsum := (hs.mul_left K).of_nonneg_of_le (fun p => norm_nonneg (F p)) h
  refine ⟨hsum, (hsum.tsum_le_tsum h (hs.mul_left K)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ht hK

theorem ProductRule.finite (r : ProductRule s t C) (l : ℕ)
    (S : Finset (ℕ × ℕ)) (F : ℕ × ℕ → E) (hK : 0 ≤ K)
    (hb : ∀ p ∈ S, F p ≠ 0 → Interacts p.1 p.2 l ∧
      ‖F p‖ ≤ K * (dyadicWeight (-s) p.1 * dyadicWeight (-t) p.2)) :
    dyadicWeight t l * ‖∑ p ∈ S, F p‖ ≤ C*K := by
  obtain ⟨b,hb0,hs,ht,hm⟩ := r.majorant l
  have h (p) (hp : p ∈ S) : ‖F p‖ ≤ K * b p := by
    by_cases hz : F p = 0
    · rw [hz,norm_zero]; exact mul_nonneg hK (hb0 _)
    obtain ⟨ha,he⟩ := hb p hp hz
    exact he.trans (mul_le_mul_of_nonneg_left (hm _ _ ha) hK)
  have he := (norm_sum_le S F).trans (sum_le_sum h)
  rw [← mul_sum] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left
    ((hs.sum_le_tsum S (fun _ _ => hb0 _)).trans ht) hK)
  apply (mul_le_mul_of_nonneg_left hh (weight_pos t l).le).trans
  rw [weight_neg]
  exact le_of_eq (by have := weight_pos t l; field_simp)

end Kawasaki
