import Kawasaki.RadiusTime

/-! The real cutoffs agree with any of the canonical Wick versions, at every negative order. -/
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

theorem Canonical.radius (h : Canonical M a d ν A χ Φ) (ha : 0 < a)
    (hd : 0 < d) (hν : 0 < ν) (hc : 0 < χ) (hm : m ≤ 4) (hs : 0 < s)
    (hμ : MeasurePreserving (Kawasaki.coeff H (-1)) μ Φ.toMeasure)
    (hf : WickVersion μ (wickScale a d ν) m F) :
    RadiusLimits μ (wickScale a d ν) m F := by
  have hD := scale_pos ha hd hν
  obtain ⟨_,γ,_,hr,hw⟩ := gaussian_wick H M hD
  have hd' := (h.square H ha hd hν hc).pull (coeff_embedding H (-1)) hr.map_eq hμ.map_eq
  have he : γ.toMeasure ≪ μ := by
    apply Reversal.lift_ac (coeff_embedding H _)
    rw [hr.map_eq,hμ.map_eq]
    obtain ⟨_,_,_,_,hn⟩ := h
    exact hn.ac_rev
  obtain ⟨S,hS⟩ := hw m hm
  obtain ⟨G,hG,eg,_⟩ := hS.2 s hs
  obtain ⟨L,hL,el,_⟩ := (hS.transfer hr hd').2 s hs
  have hh : G =ᵐ[γ.toMeasure] F := by
    filter_upwards [he.ae_le (hL.agrees hf)] with x hx
    exact coeff_injective H _ ((eg x).trans ((el x).symm.trans hx))
  have hf' := hG.congr hf.meas hh
  exact (radius_gaussian hr hD hm hs hf').transfer hf' hd'

theorem stationary_radius (h : StationarySolution Q Y M a d ν A χ U V)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : 0 < χ) (hm : m ≤ 4) (hs : 0 < s)
    (hf : WickVersion (Q.map (Y.field zero_lt_one 0)) (wickScale a d ν) m F) :
    RadiusLimits (Q.map (Y.field zero_lt_one 0)) (wickScale a d ν) m F := by
  haveI := Measure.isProbabilityMeasure_map (μ := Q) (Y.measurable zero_lt_one 0).aemeasurable
  obtain ⟨Φ,hΦ,_⟩ := canonical_critical H M A ha hd hν hc
  apply hΦ.radius ha hd hν hc hm hs _ hf
  refine ⟨(coeff_embedding _ _).measurable,?_⟩
  rw [Measure.map_map (coeff_embedding _ _).measurable (Y.measurable _ _)]
  exact Reversal.critical_law h ha hd hν hc.ne' hΦ

end Kawasaki.Wick

