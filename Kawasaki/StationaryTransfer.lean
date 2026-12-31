import Kawasaki.CanonicalRadius

/-! l:wick-transfer. The stationary choices U and V are Gaussian Wick versions themselves, for the original cutoff and the sharp disk. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {D M s a d ν A χ r p T : ℝ} {m : ℕ}
    {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {μ : Measure (Little H (-1))} [IsProbabilityMeasure μ]
    {Y : FieldVersions H W} {U V : WickMap H} {S : Little H (-1) → Spectrum}
    {Q : Measure W} [IsProbabilityMeasure Q] {F : WickMap H}

def BothApproximations (P : Measure W) (Y : FieldVersions H W) (D : ℝ) (m : ℕ)
    (F : WickMap H) : Prop :=
  ∀ T : ℝ, ∀ (q : ℝ≥0∞) [Fact (1 ≤ q)], q ≠ ∞ →
    (∀ᵐ w ∂P, MemLp (fun t => F (Y.base (w,t))) q (volume.restrict (Ioc 0 T))) ∧
      ∀ b : Bool, TendstoInMeasure P
        (fun J => asTimeLp (volume.restrict (Ioc 0 T)) q (radiusCut H (1/8) D m b J ∘ Y.base))
        atTop (asTimeLp (volume.restrict (Ioc 0 T)) q (F ∘ Y.base))

def CutoffLimits (P : Measure W) (Y : FieldVersions H W) (M D : ℝ)
    (U V : WickMap H) : Prop :=
    (∃ γ : ProbabilityMeasure (Little H (-1)),
      MeasurePreserving (coeff H (-1)) γ.toMeasure (reference M D) ∧
      WickVersion γ.toMeasure D 2 U ∧ WickVersion γ.toMeasure D 3 V) ∧
    BothApproximations P Y D 2 U ∧ BothApproximations P Y D 3 V

theorem stationary_transfer (h : StationarySolution Q Y M a d ν A χ U V)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : 0 < χ) (hac : P ≪ Q) :
    CutoffLimits P Y M (wickScale a d ν) U V := by
  let D := wickScale a d ν
  let μ := Q.map (Y.field zero_lt_one 0)
  haveI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (Y.measurable zero_lt_one _).aemeasurable
  obtain ⟨Φ,hΦ,_⟩ := canonical_critical H M A ha hd hν hc
  have hi := Reversal.critical_law h ha hd hν hc.ne' hΦ
  have hμ : MeasurePreserving (coeff H (-1)) μ Φ.toMeasure := by
    refine ⟨(coeff_embedding _ _).measurable,?_⟩
    unfold μ
    rw [Measure.map_map (coeff_embedding _ _).measurable (Y.measurable _ _)]
    exact hi
  have hcut (m : ℕ) (hm : m ≤ 4) (F : WickMap H) (hf : WickVersion μ D m F) :
      BothApproximations P Y D m F := by
    have hl := FieldVersions.marginal (h.reversible _ zero_lt_one)
    have hs := stationary_radius (s := 1/8) h ha hd hν hc hm (by norm_num) hf
    intro T q hq hq'
    have hu : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), Q.map (fun w => Y.base (w,t)) = μ :=
      ae_of_all _ hl
    exact ⟨hac.ae_le (marginal_path_lp hq' (Y.joint _) hu hf.meas hf.moments),
      fun b => hs.time hf hl hac b (volume.restrict (Ioc 0 T)) q hq'⟩
  obtain ⟨hU,hV⟩ := h.powers hc.ne'
  refine ⟨?_,hcut 2 (by norm_num) U hU.1,hcut 3 (by norm_num) V hV.1⟩
  obtain ⟨_,γ,_,hg,hg'⟩ := gaussian_wick H M (scale_pos ha hd hν)
  have he : γ.toMeasure ≪ μ := by
    apply Reversal.lift_ac (coeff_embedding H _)
    rw [hg.map_eq,hμ.map_eq]
    obtain ⟨_,_,_,_,hn⟩ := hΦ
    exact hn.ac_rev
  obtain ⟨_,hu⟩ := hg' 2 (by norm_num)
  obtain ⟨_,hv⟩ := hg' 3 (by norm_num)
  obtain ⟨U',hu',_,_⟩ := hu.2 (1/8) (by norm_num)
  obtain ⟨V',hv',_,_⟩ := hv.2 (1/8) (by norm_num)
  obtain ⟨hx,hy⟩ := Reversal.wick_agreement h ha hd hν hg hc.ne' hu' hv'
  exact ⟨γ,hg,hu'.congr hU.1.meas (he.ae_le hx.symm),hv'.congr hV.1.meas (he.ae_le hy.symm)⟩

end Kawasaki.Wick

