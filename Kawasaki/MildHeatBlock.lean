import Kawasaki.MildHeatSymbol

/-! Annular bounds for the homogeneous and forced propagators without a loss of one derivative. -/
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
open Finset
variable {F : ℝ → Spectrum} {z : Spectrum} {f : ℝ → ℝ} {r T : ℝ}

variable {P g : Plane → ℝ} {c d γ : ℝ} {L : ℝ} {m : ℕ}
open scoped ComplexConjugate

theorem heat_block_bound (h : Cutoff ρ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j s, 0 ≤ s → ∀ u : Spectrum, u 0 = 0 ∨ m ≠ 0 →
      ‖block ρ j (heat m s u)‖ ≤ C * heatCost m j s * ‖block ρ j u‖ := by
  obtain ⟨C,hC,hk⟩ := (ring_gap h m).block_norm h
  refine ⟨C,hC,fun j s hs u hu => ?_⟩
  rw [heat_block h hu,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (heatCost_pos _ _ _),mul_comm C,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hk _ (by positivity) _ (by linarith [width_ge j]) _ _)
    (heatCost_pos _ _ _).le

theorem heat_bound (h : Cutoff ρ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j s, 0 ≤ s → ∀ u : Spectrum, u 0 = 0 ∨ m ≠ 0 →
      ∀ B, BesovBound ρ roughOrder u B →
        ‖block ρ j (heat m s u)‖ ≤ C * heatCost m j s * dyadicWeight (1/8) j * B := by
  obtain ⟨C,hC,h⟩ := heat_block_bound h m
  refine ⟨C,hC,fun j s hs u hu B hb => ?_⟩
  refine (h j s hs u hu).trans ?_
  rw [mul_assoc _ (dyadicWeight _ _) B]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le (heatCost_pos _ _ _).le)
  have hh := mul_le_mul_of_nonneg_left (hb j) (weight_pos (1/8) j).le
  simpa only [blockSize,roughOrder,← mul_assoc,weight_neg,mul_inv_cancel₀ (weight_pos (1/8) j).ne',one_mul] using hh

end Kawasaki.Comparison

