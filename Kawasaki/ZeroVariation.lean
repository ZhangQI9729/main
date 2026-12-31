import Kawasaki.Bernstein
import Kawasaki.MarkMaximal

/-! Degenerate cases of the maximal and Bernstein inequalities. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem.Chain
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F : Marked Ω I}
    {a b C : ℝ} (h : Chain ℓ μ X) (label : S → S → I)

theorem zero_bound (hb : MarkBound F 0) : h.compensated label F a = 0 := by
  have he (r : ℝ) (w : Ω) (i : I) : F r w i = 0 := abs_nonpos_iff.mp (hb r w i)
  funext t w
  simp [compensated,jumping,StepPath.jumpSum,compensating,charge,show F = (fun _ _ _ => 0) from
    funext fun r => funext fun v => funext fun i => he r v i]

variable [Nonempty S] [IsProbabilityMeasure μ]
    (hf : PredictableMark h.past a F) (hc : 0 ≤ C) (hb : MarkBound F C) (hr : ℓ.Runs a)
include hf hc hb hr

theorem zero_variation (hab : a ≤ b) (hv : ∀ᵐ w ∂μ, J.variation X label F a b w ≤ 0) :
    ∀ᵐ w ∂μ, ∀ t ∈ Set.Icc a b, h.compensated label F a t w = 0 := by
  have he := h.mark_isometry label hf hc hb hr b
  have hz : (∫ w, h.compensated label F a b w ^ 2 ∂μ) = 0 :=
    he.trans (integral_eq_zero_of_ae (hv.mono fun _ hw =>
      le_antisymm hw (variation_nonneg _ _ _ _ _ _ _)))
  have hm := h.compensated_martingale label hf hb.localEnvelope hr
  have hg := h.comp_regular label hc hb hf b
  obtain ⟨hi,hp⟩ := doob_sq hm hg hab (h.compensated_allLp label hc hb hf hr hab 2 (by norm_num))
  rw [hz,mul_zero] at hp
  have hu := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp
    (le_antisymm hp (integral_nonneg fun _ => sq_nonneg _))
  filter_upwards [hu] with w hw t ht
  exact abs_nonpos_iff.mp ((hg.le_peak ht w).trans_eq (sq_eq_zero_iff.mp hw))

end Kawasaki.JumpSystem.Chain

