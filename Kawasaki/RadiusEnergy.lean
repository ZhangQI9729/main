import Kawasaki.PowerTranslation
import Kawasaki.RadiusTime
import Kawasaki.EnergyExistence

/-! Spatial integrals of the Wick polynomials in the Gibbs density at arbitrary positive real radii. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
open Chaos RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {D M s a d ν A χ p T : ℝ} {m : ℕ}
    {W : Type} [MeasurableSpace W] {P Q : Measure W}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {μ γ : Measure (Little H (-1))} [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    {Y : FieldVersions H W} {U V : WickMap H} {F : Little H (-1) → Little H (-s)}
    {r : ℕ → ℝ} {Φ : ProbabilityMeasure Spectrum}
variable {E : Spectrum → ℝ} {R : ℝ} {b : Bool}

def radiusEnergy (H : Cutoff ρ) (D : ℝ) (m : ℕ) (b : Bool) (R : ℝ) (z : Spectrum) :=
  (Kawasaki.coeff H (-1) (powerAt H (-1) D m b R z) 0).re

theorem radiusEnergy_integral (H : Cutoff ρ) (D : ℝ) (m : ℕ) (b : Bool) (R : ℝ)
    {z : Spectrum} (hz : RealSpectrum z) :
    radiusEnergy H D m b R z =
      ∫ v, Kawasaki.H m (cutAt ρ b R z v).re (varianceAt ρ D b R) ∂haarTorus := by
  have he : Kawasaki.coeff H (-1) (powerAt H (-1) D m b R z) 0 =
      Complex.ofReal (∫ v, Kawasaki.H m (cutAt ρ b R z v).re (varianceAt ρ D b R) ∂haarTorus) := by
    rw [powerAt_coeff,polynomialAt,fourierT,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with v
    rw [hermiteT_real (projected_real H hz b R v)]
    simp
  exact congrArg Complex.re he

theorem radiusEnergy_meas (H : Cutoff ρ) (D : ℝ) (m : ℕ) (b : Bool) (R : ℝ) :
    Measurable (radiusEnergy H D m b R) :=
  (Complex.continuous_re.comp ((coeff_cont H (-1) 0).comp
    (powerAt_cont H _ _ _ _ _))).measurable

theorem radiusEnergy_nat (H : Cutoff ρ) (M D : ℝ) (m J : ℕ) :
    radiusEnergy H D m true J =ᵐ[reference M D] sharpEnergy D m J := by
  filter_upwards [reference_real M D] with z hz
  rw [radiusEnergy,powerAt_nat,sharp_coeff H _ _ _ _ _ hz,Complex.ofReal_re]


variable {V₀ : Little H (-1) → Little H (-1)}

omit [IsProbabilityMeasure γ] in
theorem EnergyLimit.mean (he : EnergyLimit M D m E)
    (hg : MeasurePreserving (Kawasaki.coeff H (-1)) γ (reference M D))
    (hv : WickVersion γ D m V₀) (hr : RadiusLimits (s := 1) γ D m V₀) :
    ∀ᵐ x ∂γ, E (Kawasaki.coeff H (-1) x) = (Kawasaki.coeff H (-1) (V₀ x) 0).re := by
  have hnat : unitRadii Nat.cast := fun _ => ⟨le_rfl,by linarith⟩
  have hp := probability_of_moments (fun n => hr.1 true (n:ℕ)) hv.moments (hr.2 true _ hnat)
  obtain ⟨φ,hφ,h₁⟩ := he.probability.exists_seq_tendsto_ae
  obtain ⟨ψ,hψ,h₂⟩ := (hp.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  have hh := ae_all_iff.mpr (radiusEnergy_nat H M D m)
  filter_upwards [hg.quasiMeasurePreserving.ae (h₁.and hh),h₂] with x hx hy
  apply tendsto_nhds_unique (hx.1.comp hψ.tendsto_atTop)
  apply (((Complex.continuous_re.comp (coeff_cont H (-1) 0)).tendsto (V₀ x)).comp hy).congr
  exact fun n => hx.2 (φ (ψ n))

theorem EnergyLimit.real_radius (he : EnergyLimit M D m E) (H : Cutoff ρ) (hD : 0 < D)
    (hm : m ≤ 4) (b : Bool) (hp : 1 ≤ p) :
    Tendsto (fun R => eLpNorm (radiusEnergy H D m b R - E) (ENNReal.ofReal p) (reference M D))
      atTop (𝓝 0) := by
  obtain ⟨_,γ,_,hg,hf⟩ := gaussian_wick H M hD
  obtain ⟨U,hU⟩ := hf m hm
  obtain ⟨V,hv,_⟩ := hU.2 1 zero_lt_one
  have hr := radius_gaussian hg hD hm zero_lt_one hv
  have hx := he.mean hg hv hr
  have ht := ENNReal.Tendsto.const_mul (hr.elp hv b hp)
    (Or.inr (ENNReal.ofReal_ne_top (r := coefficientCost (-1) 0)))
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le _) (fun R => ?_)
  rw [← eLpNorm_comp_measurePreserving (g := radiusEnergy H D m b R - E)
    ((radiusEnergy_meas H D m b R).sub he.1).aestronglyMeasurable hg]
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
  filter_upwards [hx] with x h
  simp only [Function.comp_apply,Pi.sub_apply,h,radiusEnergy,← Complex.sub_re]
  have hu := coeff_norm H (-1) (radiusCut H 1 D m b R x - V x) 0
  rw [coeff_sub,Pi.sub_apply] at hu
  exact (Complex.abs_re_le_norm _).trans hu

end Kawasaki.Wick

