import Kawasaki.GibbsGap

/-! A probability measure on spectra given by the normalized exponential
of a measurable potential. The integral of the unnormalized weight is
recovered from the probability identity, without assuming integrability. -/
open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate NNReal ENNReal
noncomputable section
namespace Kawasaki
variable {D a d ν A M : ℝ} {k : Frequency} {i : RealMode}
namespace Wick
open RealMode Quadratic

variable {r : ℝ} {Γ : Measure Spectrum} {Φ : ProbabilityMeasure Spectrum}
  {V : Spectrum → ℝ} {Z : ℝ}

def densityFn (V : Spectrum → ℝ) (Z : ℝ) (u : Spectrum) :=
  ENNReal.ofReal (exp (V u) / Z)

theorem density_meas (hV : Measurable V) (Z : ℝ) : Measurable (densityFn V Z) :=
  (hV.exp.div_const Z).ennreal_ofReal

structure Normalized (Γ : Measure Spectrum) (Φ : ProbabilityMeasure Spectrum)
    (V : Spectrum → ℝ) (Z : ℝ) : Prop where
  measurable : Measurable V
  positive : 0 < Z
  finite : Integrable (fun u => exp (V u)) Γ
  mass : ∫ u, exp (V u) ∂Γ = Z
  law : Γ.withDensity (densityFn V Z) = (Φ : Measure Spectrum)

theorem normalized_of_probability (hV : Measurable V) (hZ : 0 < Z)
    (he : Γ.withDensity (densityFn V Z) = (Φ : Measure Spectrum)) : Normalized Γ Φ V Z := by
  have hi : ∫⁻ u, densityFn V Z u ∂Γ = 1 := by
    rw [← Measure.restrict_univ (μ := Γ),← withDensity_apply _ MeasurableSet.univ,he,measure_univ]
  have hp : 0 ≤ᶠ[ae Γ] (fun u => exp (V u) / Z) :=
    Eventually.of_forall fun _ => (div_pos (exp_pos _) hZ).le
  have hf : Integrable (fun u => exp (V u) / Z) Γ :=
    ⟨(hV.exp.div_const Z).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hp).mpr (hi.trans_lt ENNReal.one_lt_top)⟩
  have he' : (∫ u, exp (V u) / Z ∂Γ) = 1 := by
    apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hp) zero_le_one).mp
    rw [ofReal_integral_eq_lintegral_ofReal hf hp,ENNReal.ofReal_one]
    exact hi
  rw [integral_div] at he'
  refine ⟨hV,hZ,?_,(div_eq_one_iff_eq hZ.ne').mp he',he⟩
  simpa only [div_mul_cancel₀ _ hZ.ne'] using hf.mul_const Z

def partition (M D r : ℝ) := exp (r/2*M^2+logZ (weight D) r)

theorem quadratic_law (M : ℝ) (hD : 0 < D) (hr : r < 4*π^2*D) :
    (reference M D).withDensity (densityFn (fun u => r/2 * energy M D u) (partition M D r)) =
      (product (shifted (weight D) r)).map (assemble M) := by
  obtain ⟨c,hc,hc'⟩ := gap hD hr
  have he := density (RealMode.weight_sum hD) (RealMode.weight_pos hD) hc hc' cut_cofinal
  rw [reference,← map_density _ (OU.assemble_meas M)
    (density_meas (measurable_const.mul (energy_meas M D)) _),← he]
  congr 2
  funext x
  simp only [Function.comp_apply,densityFn,energy,read_assemble,partition,← exp_sub,limitDensity]
  congr 2
  ring

end Wick
end Kawasaki
