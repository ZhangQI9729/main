import Kawasaki.ReversalMoments

/-! Almost sure reality of the score and the identity between full disks and coordinate projections. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M s K : ℝ} {z : Spectrum}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}

variable (h : StationarySolution P Y M a d ν A χ U V) (hc : χ ≠ 0)
local notation "μY" => P.map (Y.field zero_lt_one 0)

include h hc in
omit [IsProbabilityMeasure P] in
theorem real_score_ae : ∀ᵐ x ∂μY, RealSpectrum (scoreSpectrum V a d ν A χ x) := by
  have hm : ∀ᵐ x ∂μY, RealSpectrum (coeff H (-1) x) := by
    apply (ae_map_iff (Y.measurable zero_lt_one 0).aemeasurable
      (Comparison.real_closed.measurableSet.preimage (continuous_pi (coeff_cont H (-1))).measurable)).mpr
    exact h.mass.mono fun w hw => (hw 0 le_rfl 1 zero_lt_one).2
  obtain ⟨u,_,he⟩ := (h.powers hc).2.1.prob.exists_seq_tendsto_ae
  filter_upwards [hm,he] with x hx hl
  apply score_real hx
  apply Comparison.real_closed.mem_of_tendsto
    ((continuous_pi (coeff_cont H (-(1/8)))).continuousAt.tendsto.comp hl)
  filter_upwards with J
  change RealSpectrum (coeff H (-(1/8)) (wickField H (-1) (-(1/8))
    (wickScale a d ν) 3 (u J) x))
  rw [wickField_coeff]
  exact Comparison.wick_real H hx _ _ _

include h hc in
omit [IsProbabilityMeasure P] in
theorem partial_score_ae {φ : TorusDist.Test} (hr : ∀ x, conj (φ.val x) = φ.val x)
    (hm : fourierT φ.val 0 = 0) :
    ∀ᵐ x ∂μY, ∀ J, partialScore V a d ν A χ φ J x =
      ∑ i ∈ cut J, score V a d ν A χ i x * read (fourierT φ.val) i := by
  filter_upwards [real_score_ae h hc] with x hx J
  unfold partialScore
  rw [← disk_pair hx (real_of_real_test hr) hm J]
  simp only [read_score]

include h in
theorem score_lp (i : RealMode) : AllLp μY (score V a d ν A χ i) := by
  haveI := Measure.isProbabilityMeasure_map (μ := P) (Y.measurable zero_lt_one 0).aemeasurable
  unfold score
  simp only [div_eq_mul_inv]
  exact ((coord_lp h i).mul (AllLp.const _)).add (correction_lp h _).2

end Kawasaki.Reversal

