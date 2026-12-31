import Kawasaki.CutPotential
import Kawasaki.GaussianAC

/-! Transfer of the sharp cubic cutoff to the stationary marginal,
and equality of the limiting score with the directional derivative. -/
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


include h in
omit [IsProbabilityMeasure P] in
theorem coordinates_inverse :
    ∀ᵐ x ∂P.map (Y.field zero_lt_one 0),
      assemble (M:ℂ) (coordinates H (-1) x) = coeff H (-1) x := by
  apply (ae_map_iff (Y.measurable _ _).aemeasurable (measurableSet_eq_fun
    ((OU.assemble_meas _).comp (coordinates_cont _ _).measurable)
    (coeff_embedding _ _).measurable)).mpr
  filter_upwards [h.mass] with w hw
  have hu := hw 0 le_rfl 1 zero_lt_one
  rw [Function.comp_apply,coordinates_eq,← hu.1,assemble_read hu.2]

include h ha hd hν hc

theorem cubic_limit : TendstoInMeasure (P.map (Y.field zero_lt_one 0))
    (TwoCutoffs H (1/8) (wickScale a d ν) 3 true) atTop V := by
  haveI := Measure.isProbabilityMeasure_map (Y.measurable zero_lt_one 0).aemeasurable (μ := P)
  obtain ⟨γ,_,hr,hw⟩ := (gaussian_wick H M (scale_pos ha hd hν)).2
  obtain ⟨_,hg⟩ := hw 3 (by norm_num)
  obtain ⟨W₀,hW,_,hl⟩ := hg.2 (1/8) (by norm_num)
  have hi := cutoff_lp hr (1/8) 3 true
  have ht := ENNReal.tendsto_ofReal (hl true 1 le_rfl)
  simp only [ENNReal.ofReal_zero,Real.rpow_one] at ht
  have hp : TendstoInMeasure γ.toMeasure (TwoCutoffs H (1/8) (wickScale a d ν) 3 true)
      atTop W₀ := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      (fun n => (hi n).integrable.aestronglyMeasurable) hW.meas.aestronglyMeasurable ?_
    apply ht.congr
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm]
    exact ofReal_integral_norm_eq_lintegral_enorm ((hi n).sub hW.moments).integrable
  have hac := marginal_ac h ha hd hν hr
  have he := Kawasaki.wick_agreement hac (h.powers hc).2.1.prob hW.prob
  exact TendstoInMeasure.congr (fun _ => EventuallyEq.rfl) he.symm
    (inMeasure_of_ac hac (fun n => (cutoff_meas _ _ _ _ _ n).aestronglyMeasurable) hp)

theorem grad_score (hφ : StrictMono φ) (i : RealMode)
    (hl : ∀ᵐ x ∂product (weight (wickScale a d ν)),
      Tendsto (fun n => cutPotential M a d ν A χ (φ n) x) atTop
        (𝓝 (potentialModes M a d ν A χ E x))) :
    ∀ᵐ x ∂P.map (Y.field zero_lt_one 0), grad (weight (wickScale a d ν)) i
      (potentialModes M a d ν A χ E) (coordinates H (-1) x) = score V a d ν A χ i x := by
  obtain ⟨ψ,hψ,hc'⟩ := ((cubic_limit h ha hd hν hc).comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  have hf := first_lim (RealMode.weight_pos (scale_pos ha hd hν) i) hl
  have hh := ae_of_ae_map (coordinates_cont _ _).measurable.aemeasurable
    ((modes_ac h ha hd hν).ae_le hf)
  filter_upwards [hh,hc',coordinates_inverse h] with x hx hx' he
  have ht := ((continuous_apply i).comp (coordinates_cont H (-(1/8)))).continuousAt.tendsto.comp hx'
  have ht' := (tendsto_const_nhds (x := wickScale a d A * coordinates H (-1) x i)).sub
    (ht.const_mul (wickScale a d χ))
  have hq : first (line (potentialModes M a d ν A χ E) i (coordinates H (-1) x)) =
      wickScale a d A * coordinates H (-1) x i - wickScale a d χ *
        coordinates H (-(1/8)) (V x) i := by
    refine tendsto_nhds_unique (hx.comp hψ.tendsto_atTop) (ht'.congr' ?_)
    filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually (eventual_cut i)] with n hn
    change i ∈ cut (φ (ψ n)) at hn
    exact (show first (line (cutPotential M a d ν A χ (φ (ψ n))) i (coordinates H (-1) x)) =
      wickScale a d A * coordinates H (-1) x i - wickScale a d χ *
        coordinates H (-(1/8)) (TwoCutoffs H (1/8) (wickScale a d ν) 3 true (φ (ψ n)) x) i by
      rw [cut_grad H (-(1/8)) _ _ _ _ _ _ hn,he,TwoCutoffs]).symm
  rw [grad,hq,score,correction]
  ring

end Kawasaki.Reversal

