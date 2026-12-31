import Kawasaki.FieldLogDerivative

/-! §7, p:critical-identification and the one-time identification
in th:identify. There is no assumed formula for the stationary law. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M D s K : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}

open Wick Quadratic
variable {E : Spectrum → ℝ} {φ : ℕ → ℕ}
variable (h : StationarySolution P Y M a d ν A χ U V)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : χ ≠ 0)


variable {Φ : ProbabilityMeasure Spectrum}

set_option maxHeartbeats 700000 in
include h ha hd hν hc in
theorem critical_law (hg : Canonical M a d ν A χ Φ) : P.map Y.initial = Φ := by
  obtain ⟨_,E,Z,hE,hz⟩ := hg
  obtain ⟨φ,hφ,hl⟩ := cut_limit (scale_pos ha hd hν) A χ (hE hc)
  haveI := Measure.isProbabilityMeasure_map (Y.measurable zero_lt_one 0).aemeasurable (μ := P)
  haveI := Measure.isProbabilityMeasure_map (coordinates_cont H (-1)).measurable.aemeasurable
    (μ := P.map (Y.field zero_lt_one 0))
  have hm : Measurable (potentialModes M a d ν A χ E) := hz.measurable.comp (OU.assemble_meas _)
  have hu := RealMode.weight_pos (scale_pos ha hd hν)
  have hs : ∫ x, exp (potentialModes M a d ν A χ E x) ∂product (weight (wickScale a d ν)) = Z := by
    have he := hz.mass
    rw [reference,integral_map (OU.assemble_meas _).aemeasurable
      hz.measurable.exp.aestronglyMeasurable] at he
    exact he
  have he := identify (modes_ac h ha hd hν) hu hm hz.positive hs fun i =>
    ⟨_,_,_,field_log h ha hd hν hc hφ i hm hl,
      along_of_quartic (hu i) hm hl ((hφ.tendsto_atTop.eventually (eventual_cut i)).mono
        fun _ hi x => cut_quartic H _ _ _ _ _ _ hi x)⟩
  rw [field_reconstruction h,← he,← hz.law]
  exact map_density (product (weight (wickScale a d ν))) (OU.assemble_meas M)
    (density_meas hz.measurable Z)

end Kawasaki.Reversal

namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {a d ν A χ M : ℝ} {Φ : ProbabilityMeasure Spectrum}

theorem critical_identification (H : Cutoff ρ) (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν)
    (hc : χ ≠ 0) (hg : Canonical M a d ν A χ Φ) :
    StationaryMarginal H M a d ν A χ Φ := by
  intro W m P hp Y U V h
  exact Reversal.critical_law h ha hd hν hc hg

theorem identification (H : Cutoff ρ) (M A : ℝ) (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν)
    (hχ : 0 < χ ∨ (χ = 0 ∧ A < 4*π^2*ν)) :
    ∃! Φ, Canonical M a d ν A χ Φ ∧ StationaryMarginal H M a d ν A χ Φ := by
  rcases hχ with hc|⟨rfl,hA⟩
  · obtain ⟨Φ,hΦ,_⟩ := canonical_critical H M A ha hd hν hc
    exact ⟨Φ,⟨hΦ,critical_identification H ha hd hν hc.ne' hΦ⟩,fun _ h => h.1.unique hΦ⟩
  obtain ⟨hs,hg,_⟩ := gaussian_identification H M ha hd hν hA
  exact ⟨_,⟨hg,hs⟩,fun _ h => h.1.unique hg⟩

end Kawasaki.Wick

