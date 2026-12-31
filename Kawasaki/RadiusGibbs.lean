import Kawasaki.RadiusEnergy
import Kawasaki.CanonicalLaw

/-! The Gibbs density with the integrated powers defined by either of the two fields at real cutoff radii. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
open Chaos
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {D M s a d ν A χ p T : ℝ} {m : ℕ}
    {W : Type} [MeasurableSpace W] {P Q : Measure W}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {μ γ : Measure (Little H (-1))} [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    {Y : FieldVersions H W} {U V : WickMap H} {F : Little H (-1) → Little H (-s)}
    {r : ℕ → ℝ} {Φ : ProbabilityMeasure Spectrum}
variable {E : Spectrum → ℝ} {R : ℝ} {b : Bool}

def IntegratedWick (ρ : Plane → ℝ) (M D : ℝ) (m : ℕ) (E : Spectrum → ℝ) :=
  Measurable E ∧ AllLp (reference M D) E ∧
    ∀ b : Bool, ∀ p : ℝ, 1 ≤ p → Tendsto (fun R : ℝ => eLpNorm
      (fun z => (∫ v, Kawasaki.H m (cutAt ρ b R z v).re (varianceAt ρ D b R) ∂haarTorus) - E z)
        (ENNReal.ofReal p) (reference M D)) atTop (𝓝 0)

theorem EnergyLimit.integrated (he : EnergyLimit M D m E) (H : Cutoff ρ) (hD : 0 < D)
    (hm : m ≤ 4) : IntegratedWick ρ M D m E := by
  refine ⟨he.1,he.moments H hD hm,?_⟩
  intro b p hp
  apply (he.real_radius H hD hm b hp).congr
  intro R
  apply eLpNorm_congr_ae
  filter_upwards [reference_real M D] with z hz
  rw [Pi.sub_apply,radiusEnergy_integral H _ _ _ _ hz]

theorem Canonical.real_gibbs (h : Canonical M a d ν A χ Φ)
    (H : Cutoff ρ) (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) :
    let D := wickScale a d ν
    let σsq := 1/(a*d^2)
    ∃ (E₂ E₄ : Spectrum → ℝ) (Z : ℝ),
      IntegratedWick ρ M D 2 E₂ ∧ IntegratedWick ρ M D 4 E₄ ∧
      Normalized (reference M D) Φ (fun z => A/σsq * E₂ z - χ/(2*σsq) * E₄ z) Z := by
  intro D σsq
  obtain ⟨he,F,Z,hf,hz⟩ := h
  have hD := scale_pos ha hd hν
  have hF : ∃ E, EnergyLimit M D 4 E ∧
      Normalized (reference M D) Φ (potential M a d ν A χ E) Z := by
    by_cases hc : χ = 0
    · obtain ⟨E,hE,_⟩ := energy_exists H M hD le_rfl
      refine ⟨E,hE,?_⟩
      have heq : potential M a d ν A χ E = potential M a d ν A χ F := by
        funext z
        simp [potential,hc]
      rw [heq]
      exact hz
    exact ⟨F,hf hc,hz⟩
  obtain ⟨E,hE,hZ⟩ := hF
  exact ⟨_,E,Z,he.integrated H hD (by decide),hE.integrated H hD le_rfl,hZ⟩

end Kawasaki.Wick

