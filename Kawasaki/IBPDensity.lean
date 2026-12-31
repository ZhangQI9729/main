import Kawasaki.IBPRotation

/-! l:gaussian-ac with exactly the moment and IBP inputs, without any dynamics or independence assumption on μ. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Reversal
open RealMode Chaos
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {X : W → Modes} {g : RealMode → W → ℝ} {D M : ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ}

theorem probability_density {μ γ : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (ha : μ ≪ γ) : ∃ f : W → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      Integrable f γ ∧ (∫ x, f x ∂γ) = 1 ∧ μ = γ.withDensity (fun x => ENNReal.ofReal (f x)) := by
  refine ⟨fun x => (μ.rnDeriv γ x).toReal,(Measure.measurable_rnDeriv _ _).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg,Measure.integrable_toReal_rnDeriv,?_,?_⟩
  · simpa using (integral_rnDeriv_smul (f := fun _ => (1:ℝ)) ha)
  · refine (Measure.withDensity_rnDeriv_eq _ _ ha).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [Measure.rnDeriv_lt_top μ γ] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm

theorem CylinderIBP.density {μ γ : Measure (Little H (-1))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    {g : RealMode → Little H (-1) → ℝ}
    (h : CylinderIBP μ (coordinates H (-1)) D g) (hD : 0 < D)
    (hr : MeasurePreserving (coeff H (-1)) γ (Wick.reference M D))
    (hm : ∀ᵐ x ∂μ, coeff H (-1) x 0 = (M:ℂ) ∧ RealSpectrum (coeff H (-1) x))
    (he : ∀ i, MemLp (fun x => coordinates H (-1) x i) 2 μ)
    (hg : ∀ i, MemLp (g i) 2 μ)
    (hf : Summable (fun i => weight D i * ∫ z, g i z ^ 2 ∂μ)) :
    μ ≪ γ ∧ ∃ f : Little H (-1) → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      Integrable f γ ∧ (∫ x, f x ∂γ) = 1 ∧ μ = γ.withDensity (fun x => ENNReal.ofReal (f x)) := by
  have ha : μ ≪ γ := by
    apply lift_ac (coeff_embedding H (-1))
    have hmodes := h.absolute hD (coordinates_cont _ _).measurable he hg hf
    have hcomp := hmodes.map (OU.assemble_meas M)
    rw [Measure.map_map (OU.assemble_meas _) (coordinates_cont _ _).measurable] at hcomp
    have hid : assemble (M:ℂ) ∘ coordinates H (-1) =ᵐ[μ] coeff H (-1) := by
      filter_upwards [hm] with x hx
      rw [Function.comp_apply,coordinates_eq,← hx.1,assemble_read hx.2]
    rw [Measure.map_congr hid] at hcomp
    rw [hr.map_eq]
    exact hcomp
  exact ⟨ha,probability_density ha⟩

end Kawasaki.Reversal

