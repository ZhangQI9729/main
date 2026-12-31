import Kawasaki.CriticalIdentification
import Kawasaki.GibbsCutoffs

/-! p:critical-identification as an equality of actual Radon–Nikodym derivatives on the Fourier model. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M D s K : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}

open Wick
variable (h : StationarySolution P Y M a d ν A χ U V)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : 0 < χ)
include h ha hd hν hc

theorem critical_density :
    let D := wickScale a d ν
    let Γ := reference M D
    let μ := P.map Y.initial
    EnergyLimit M D 2 (energy M D) ∧ ∃ E Z, EnergyLimit M D 4 E ∧
      0 < Z ∧ Integrable (fun u => exp (potential M a d ν A χ E u)) Γ ∧
      (∫ u, exp (potential M a d ν A χ E u) ∂Γ) = Z ∧
      μ = Γ.withDensity (densityFn (potential M a d ν A χ E) Z) ∧
      μ.rnDeriv Γ =ᵐ[Γ] densityFn (potential M a d ν A χ E) Z ∧
      AllLp Γ (fun u => exp (potential M a d ν A χ E u) / Z) := by
  intro D Γ μ
  obtain ⟨Φ,hΦ,_⟩ := canonical_critical H M A ha hd hν hc
  have hl := critical_law h ha hd hν hc.ne' hΦ
  obtain ⟨h₂,E,Z,hE,hz⟩ := hΦ
  have he := hl.trans hz.law.symm
  refine ⟨h₂,E,Z,hE hc.ne',hz.positive,hz.finite,hz.mass,he,?_,?_⟩
  · unfold μ
    rw [he]
    exact Measure.rnDeriv_withDensity _ (density_meas hz.measurable _)
  · simpa only [div_eq_mul_inv] using
      (potential_moments H ha hd hν hc A (hE hc.ne')).mul (AllLp.const Z⁻¹)

end Kawasaki.Reversal

