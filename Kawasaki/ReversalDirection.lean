import Kawasaki.ReversalGrowth

/-! Test the full distribution with a smooth function. The partial sums admit a common integrable bound. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M s K : ℝ} {z : Spectrum}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}

def direction (V : WickMap H) (a d ν A χ : ℝ) (φ : TorusDist.Test) (x : Little H (-1)) :=
  ((scoreDistribution V a d ν A χ x).action φ).re

def partialScore (V : WickMap H) (a d ν A χ : ℝ) (φ : TorusDist.Test) (J : ℕ)
    (x : Little H (-1)) := ∑ k ∈ disk J, (scoreSpectrum V a d ν A χ x (-k) * fourierT φ.val k).re

def testPrice (φ : TorusDist.Test) := ∑' k, (1+freqLen k)^3 * ‖fourierT φ.val k‖

variable (V : WickMap H) (a d ν A χ : ℝ) (φ : TorusDist.Test)

theorem partialScore_limit (x : Little H (-1)) :
    Tendsto (fun J => partialScore V a d ν A χ φ J x) atTop (𝓝 (direction V a d ν A χ φ x)) := by
  have ht := ((scoreDistribution V a d ν A χ x).summable φ).hasSum.comp disk_cofinal
  have he := (Complex.continuous_re.tendsto _).comp ht
  simpa only [direction,TorusDist.action,pairT,partialScore,scoreDistribution,Function.comp_def,
    Complex.re_sum] using he

theorem partialScore_bound (x : Little H (-1)) (J : ℕ) :
    ‖partialScore V a d ν A χ φ J x‖ ≤ scoreSize V a d ν A χ x * testPrice φ := by
  have hs : Summable (fun k => (1+freqLen k)^3 * ‖fourierT φ.val k‖) := by
    simpa using φ.property.rapid.weighted 3
  have hh := hs.mul_left (scoreSize V a d ν A χ x)
  unfold partialScore testPrice
  rw [← tsum_mul_left]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum ?_).trans (hh.sum_le_tsum _ ?_)
  · intro k _
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,← mul_assoc]
    have hu := score_growth V a d ν A χ x (-k)
    rw [freqLen_neg] at hu
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  intro k _
  have := freqLen_nonneg k
  unfold scoreSize
  positivity

theorem direction_bound (x : Little H (-1)) :
    ‖direction V a d ν A χ φ x‖ ≤ scoreSize V a d ν A χ x * testPrice φ :=
  le_of_tendsto' (partialScore_limit V a d ν A χ φ x).norm
    (partialScore_bound V a d ν A χ φ x)

end Kawasaki.Reversal

