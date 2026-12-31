import Kawasaki.UniformMartingale

/-! Càdlàg ordered integrals from a finite start, and the exact factorial identity also before the start. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F G : Marked Ω I}
    {a b t T C : ℝ} {w : Ω}
variable {ι : Type} [Fintype ι] {U : ι → Marked Ω I} {f : ι → I × ℝ → ℝ}
namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)

variable [IsProbabilityMeasure μ] [Nonempty S] (hc : 0 ≤ C) (hb : ∀ i, MarkBound (U i) C)
  (hm : ∀ x, PredictableMark h.past a (U x)) (hr : ℓ.Runs a)
include hc hb hm hr

theorem simplex_paths (c : ι → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    let Y := h.simplex label U c a j
    Martingale Y h.past μ ∧ (∀ t w, ContinuousWithinAt (fun s => Y s w) (Set.Ici t) t) ∧
      ∀ t w, ∃ z, Tendsto (fun s => Y s w) (𝓝[<] t) (𝓝 z) := by
  cases j with
  | zero => omega
  | succ j =>
    have hp := h.combo_pred label hc hb hm hr c j
    have he := h.combo_envelope label hc hb c a j
    exact ⟨h.compensated_martingale label hp he hr,
      h.compensated_right label hp he,
      fun t w => ⟨_,h.compensated_left label hp he t w⟩⟩

theorem simplex_linear (c : ι → ℝ) (j : ℕ) (t : ℝ) (w : Ω) :
    h.simplex label U c a j t w =
      ∑ i, (c i / j.factorial) * h.iterated label (U i) a j t w := by
  rcases le_total a t with ht | ht
  · simp_rw [div_mul_eq_mul_div,← sum_div,h.ordered label hc hb hm hr c j ht w]
    exact (mul_div_cancel_left₀ _ (by positivity : (j.factorial:ℝ) ≠ 0)).symm
  cases j with
  | zero => simp [simplex,iterated]
  | succ j =>
    simp only [simplex,iterated,h.compensated_before label _ ht,Pi.zero_apply,mul_zero,
      sum_const_zero]

end Kawasaki.JumpSystem.Chain

