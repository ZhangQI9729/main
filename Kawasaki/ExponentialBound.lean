import Kawasaki.ExponentialMartingale
import Kawasaki.PowerPathBound

/-! Comparison with exp(θM - θ²V) using the actual variation. -/
open MeasureTheory Real Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F : Marked Ω I}
    {a b t C θ V : ℝ}

theorem exp_charge (J : JumpSystem S B) (label : S → S → I) (x : S)
    (hb : MarkBound F C) (hθ : |θ| * C ≤ 1) (r : ℝ) (w : Ω) :
    J.charge label x (expMark θ F r w) ≤ θ * J.charge label x (F r w) +
      θ^2 * J.charge label x (fun i => (F r w i)^2) := by
  unfold charge
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hv : |θ * F r w i| ≤ 1 := (hb.scaled θ r w i).trans hθ
  have he := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le hv)
  have hh : expMark θ F r w i ≤ θ * F r w i + θ^2 * (F r w i)^2 := by
    rw [expMark]; linarith
  exact (mul_le_mul_of_nonneg_left hh (intensity_nonneg label J x i)).trans (le_of_eq (by ring))

namespace Chain
variable [IsProbabilityMeasure μ] (h : Chain ℓ μ X) (label : S → S → I)
    (hf : PredictableMark h.past a F) (hb : MarkBound F C)
include hf hb

theorem exp_cost (hθ : |θ| * C ≤ 1) (w : Ω) :
    J.compensating X label (expMark θ F) a t w ≤
      θ * J.compensating X label F a t w + θ^2 * J.variation X label F a t w := by
  have hi := h.charge_integrable label hf hb.envelope (le_refl a) w (b := t)
  have hj := h.charge_integrable label hf.square hb.square.envelope (le_refl a) w (b := t)
  have hk := h.charge_integrable label (hf.exponential θ) (hb.exponential θ).envelope (le_refl a) w (b := t)
  unfold variation compensating
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hi.const_mul θ) (hj.const_mul (θ^2))]
  exact integral_mono hk ((hi.const_mul θ).add (hj.const_mul (θ^2))) fun r =>
    J.exp_charge label (X r w) hb hθ r w

theorem exp_lower (hθ : |θ| * C ≤ 1) (ht : t ∈ Set.Icc a b) (w : Ω)
    (hv : J.variation X label F a b w ≤ V) :
    exp (θ * h.compensated label F a t w - θ^2 * V) ≤ h.exponential label F θ a t w := by
  have hm := h.compensating_mono label hf.square hb.square.localEnvelope
    (fun _ _ _ => sq_nonneg _) w ht.2
  have hj : h.jumping label (scaledMark θ F) a t w = θ*h.jumping label F a t w := by
    simp only [jumping,scaledMark,StepPath.jumpSum,mul_sum]
  have hu : J.variation X label F a t w ≤ V := le_trans hm hv
  rw [exponential,hj,exp_le_exp,compensated]
  linarith [h.exp_cost (t := t) label hf hb hθ w,mul_le_mul_of_nonneg_left hu (sq_nonneg θ)]

end Chain
end Kawasaki.JumpSystem

