import Kawasaki.InitialFourier
import Kawasaki.FreeSupport

/-! l:gaussian-support. Laws on the full support are determined by their realization at any one negative index. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem FieldVersions.full_support (Y : FieldVersions H W) :
    ∀ᵐ x ∂P.map Y.initial, x ∈ allNegative H :=
  (ae_map_iff Y.initial_meas.aemeasurable (allNegative_meas H)).mpr
    (ae_of_all _ Y.initial_support)

theorem allNegative.recover {μ : Measure Spectrum}
    (h : ∀ᵐ x ∂μ, x ∈ allNegative H) {s : ℝ} (hs : 0 < s) :
    (μ.map (coeff_embedding H (-s)).invFun).map (coeff H (-s)) = μ := by
  rw [Measure.map_map (coeff_embedding _ _).measurable
    (coeff_embedding _ _).measurable_invFun]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [h] with x hx
  obtain ⟨v,rfl⟩ := allNegative.mem hx hs
  exact congrArg (coeff H (-s)) ((coeff_embedding H (-s)).leftInverse_invFun v)

theorem allNegative.law {μ η : Measure Spectrum}
    (hμ : ∀ᵐ x ∂μ, x ∈ allNegative H) (hη : ∀ᵐ x ∂η, x ∈ allNegative H)
    (he : μ.map (coeff_embedding H (-1)).invFun = η.map (coeff_embedding H (-1)).invFun) :
    μ = η ∧ ∀ s : ℝ, 0 < s →
      μ.map (coeff_embedding H (-s)).invFun = η.map (coeff_embedding H (-s)).invFun := by
  have hx := congrArg (Measure.map (coeff H (-1))) he
  rw [recover hμ zero_lt_one,recover hη zero_lt_one] at hx
  exact ⟨hx,fun _ _ => by rw [hx]⟩

end Kawasaki

