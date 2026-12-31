import Kawasaki.EnergyConverge

/-! Variation bound obtained from the second moment of the likelihood. -/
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

theorem fluctuation [IsProbabilityMeasure P] {f : W → ℝ} {c : ℝ} (hf : MemLp f 2 P)
    (hu : ∫ w, f w ∂P = 1) (hs : ∫ w, (f w)^2 ∂P ≤ c) :
    ∫ w, |f w - 1| ∂P ≤ √(c-1) := by
  have he := variance_nonneg (X := fun w => |f w - 1|) (μ := P)
  have h : MemLp (fun w => |f w - 1|) 2 P := (hf.sub (memLp_const 1)).norm
  rw [variance_eq_sub h] at he
  simp only [Pi.pow_apply,sq_abs] at he
  have hv := variance_eq_sub hf
  rw [variance_eq_integral hf.aemeasurable,hu] at hv
  simp only [Pi.pow_apply] at hv
  exact le_sqrt_of_sq_le (by linarith)

namespace Schedule
variable [IsProbabilityMeasure Q] (S : Schedule Q σ R l)

def weight (w : Noise T) := (S.L w).toReal

omit [IsProbabilityMeasure Q] in
theorem weight_lp : MemLp S.weight 2 Q := by
  apply (memLp_two_iff_integrable_sq S.ml.ennreal_toReal.aestronglyMeasurable).mpr
  have hu := integrable_toReal_of_lintegral_ne_top ((S.ml.pow_const 2).aemeasurable)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top S.cost)
  simpa only [ENNReal.toReal_pow] using hu

theorem variation : ∫ w, |S.weight w-1| ∂Q ≤ √(exp (l.val*R^2/σ)-1) := by
  apply fluctuation S.weight_lp
  · unfold weight
    rw [integral_toReal S.ml.aemeasurable (ae_of_all _ S.fin),S.weighted.unit,
      ENNReal.toReal_one]
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top S.cost
  rw [← integral_toReal (S.ml.pow_const 2).aemeasurable
    (ae_of_all _ fun w => ENNReal.pow_lt_top (S.fin w)),
    ENNReal.toReal_ofReal (exp_pos _).le] at ht
  simpa only [weight,ENNReal.toReal_pow] using ht

end Schedule

end Kawasaki.Energy

