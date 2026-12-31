import Kawasaki.MomentNormLimit
import Kawasaki.StationaryDensity

/-! Smooth and sharp cutoff convergence in the actual Bochner Lᵖ norms over the field and over space of paths times time. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {D M s a d ν A χ r p T : ℝ} {m : ℕ}
    {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {μ : Measure (Little H (-1))} [IsProbabilityMeasure μ]
    {Y : FieldVersions H W} {U V : WickMap H} {S : Little H (-1) → Spectrum}

theorem GaussianWick.elp_time (h : GaussianWick μ D m S)
    (hr : ∀ b J, AllLp μ (TwoCutoffs H s D m b J)) (hs : 0 < s)
    (hl : ∀ t, P.map (Y.state zero_lt_one t) = μ) :
    ∃ F : Little H (-1) → Little H (-s), WickVersion μ D m F ∧
      (∀ x, coeff H (-s) (F x) = S x) ∧
      ∀ (b : Bool) (p : ℝ), 1 ≤ p →
        Tendsto (fun J => eLpNorm (TwoCutoffs H s D m b J - F) (ENNReal.ofReal p) μ)
          atTop (𝓝 0) ∧
        ∀ T : ℝ, Tendsto (fun J => eLpNorm (fun z =>
          TwoCutoffs H s D m b J (Y.base z) - F (Y.base z))
          (ENNReal.ofReal p) (P.prod (volume.restrict (Ioc 0 T)))) atTop (𝓝 0) := by
  obtain ⟨F,hf,he,hb⟩ := h.2 s hs
  have hh (b) (J) := cutoff_meas H s D m b J
  refine ⟨F,hf,he,fun b p hp => ⟨(hb b).elp (hr b) hf.moments hp,fun T => ?_⟩⟩
  let τ := volume.restrict (Ioc (0:ℝ) T)
  have hu : ∀ᵐ t ∂τ, P.map (fun w => Y.base (w,t)) = μ := ae_of_all _ hl
  have hm : Measurable Y.base := Y.joint _
  have h₁ (J) := (hr b J).time (hh b J) hm hu
  have h₂ := hf.moments.time hf.meas hm hu
  apply MomentLimit.elp _ h₁ h₂ hp
  intro q hq
  have ht := (hb b q hq).const_mul (τ.real univ)
  rw [mul_zero] at ht
  apply ht.congr
  intro J
  obtain ⟨hi,hi'⟩ := marginal_integral hm hu
    (((hh b J).sub hf.meas).norm.pow_const q)
    (((hr b J).sub hf.moments).norm_rpow (zero_le_one.trans hq))
  exact hi'.symm.trans (integral_prod _ hi).symm

end Kawasaki.Wick

