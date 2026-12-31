import Kawasaki.PowerSpaceTime

/-! l:gibbs-integrability (ii) for every stationary martingale solution in the critical regime. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {D M s a d ν A χ r p T : ℝ} {m : ℕ}
    {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {μ : Measure (Little H (-1))} [IsProbabilityMeasure μ]
    {Y : FieldVersions H W} {U V : WickMap H} {S : Little H (-1) → Spectrum}

theorem stationary_cutoffs (h : StationarySolution P Y M a d ν A χ U V)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : 0 < χ) (hm : m ≤ 4) :
    let μ := P.map (Y.field zero_lt_one 0)
    let D := wickScale a d ν
    ∃ S : Little H (-1) → Spectrum, Measurable S ∧
      (∀ F : WickMap H, WickVersion μ D m F → ∀ᵐ x ∂μ, coeff H _ (F x) = S x) ∧
      ∀ s : ℝ, 0 < s → ∃ F : Little H (-1) → Little H (-s), WickVersion μ D m F ∧
        (∀ x, coeff H (-s) (F x) = S x) ∧
        ∀ (b : Bool) (p : ℝ), 1 ≤ p →
          Tendsto (fun J => eLpNorm (TwoCutoffs H s D m b J - F) (ENNReal.ofReal p) μ)
            atTop (𝓝 0) ∧
          ∀ T : ℝ, Tendsto (fun J => eLpNorm (fun z =>
            TwoCutoffs H s D m b J (Y.base z) - F (Y.base z))
            (ENNReal.ofReal p) (P.prod (volume.restrict (Ioc 0 T)))) atTop (𝓝 0) := by
  intro μ D
  obtain ⟨Φ,hΦ,_⟩ := canonical_critical H M A ha hd hν hc
  have hi := Reversal.critical_law h ha hd hν hc.ne' hΦ
  have hμ : MeasurePreserving (coeff H (-1)) μ Φ.toMeasure := by
    refine ⟨(coeff_embedding _ _).measurable,?_⟩
    unfold μ
    rw [Measure.map_map (coeff_embedding _ _).measurable (Y.measurable _ _)]
    exact hi
  haveI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (Y.measurable zero_lt_one _).aemeasurable
  obtain ⟨_,hr,hw⟩ := canonical_wick hΦ ha hd hν hc hμ
  obtain ⟨S,hs⟩ := hw m hm
  refine ⟨S,hs.1,?_,fun s ht => hs.elp_time (hr s m) ht
    (FieldVersions.marginal (h.reversible _ zero_lt_one))⟩
  intro F hF
  obtain ⟨B,hB,he,_⟩ := hs.2 1 zero_lt_one
  filter_upwards [hF.agrees hB] with x hx using hx.trans (he x)

end Kawasaki.Wick

