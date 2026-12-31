import Kawasaki.EnergyVariation

/-! Change in bounded expectations under a scheduled shift. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}
variable {l h u : Window T} {Q : Measure (Noise T)} {w v : Noise T}
    {D E : Type} {F : Noise T → D} {G : Noise T → E} {R K : ℝ}
open Comparison
variable {b₁ b₂ : ℝ → Phase} {v₁ v₂ : Noise T}

namespace Schedule
variable [IsProbabilityMeasure Q] (S : Schedule Q σ R l)

theorem shift_test {f : Noise T → ℝ} (hf : Measurable f) (hb : ∀ w, ‖f w‖ ≤ 1) :
    |(∫ w, f w ∂Q) - ∫ w, f (S.apply w) ∂Q| ≤ √(exp (l.val*R^2/σ)-1) := by
  have he : (Q.withDensity S.L).map S.apply = Q := by
    simpa only [Measure.map_id] using S.weighted.law measurable_id S.meas S.ml
  have htest : ∫ w, f w ∂Q = ∫ w, f (S.apply w) * S.weight w ∂Q := by
    conv_lhs => rw [← he,integral_map S.meas.aemeasurable hf.aestronglyMeasurable]
    rw [integral_withDensity_eq_integral_toReal_smul S.ml (ae_of_all _ S.fin)]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  have hi := S.weight_lp.integrable (by norm_num)
  have hm : AEStronglyMeasurable (fun w => f (S.apply w)) Q :=
    (hf.comp S.meas).aestronglyMeasurable
  have hu : ∀ᵐ w ∂Q, ‖f (S.apply w)‖ ≤ 1 := ae_of_all _ fun _ => hb _
  have hj := hi.bdd_mul hm hu
  have hk := (integrable_const (1:ℝ)).mono' hm hu
  rw [htest,← integral_sub hj hk]
  refine abs_integral_le_integral_abs.trans (le_trans ?_ S.variation)
  refine integral_mono (hj.sub hk).abs (hi.sub (integrable_const 1)).abs ?_
  intro w
  dsimp
  rw [← mul_sub_one,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb _)

end Schedule

end Kawasaki.Energy

