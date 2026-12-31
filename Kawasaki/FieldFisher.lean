import Kawasaki.FisherModes

/-! §7, e:fisher. Sum the two contributions with the correct real
Fourier weights in either regime. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M D s K : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {F G : RealMode → E → ℝ}

def Fisher (μ : Measure E) (w : RealMode → ℝ) (F : RealMode → E → ℝ) :=
  Summable (fun i => w i * ∫ z, F i z ^ 2 ∂μ)

theorem Fisher.linear (hD : 0 < D)
    (hf : Fisher μ (weight D) F) (hg : Fisher μ (weight D) G)
    (hi : ∀ i, MemLp (F i) 2 μ) (hj : ∀ i, MemLp (G i) 2 μ)
    (a b : ℝ) : Fisher μ (weight D) (fun i x => a*F i x+b*G i x) := by
  unfold Fisher at *
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (RealMode.weight_pos hD _).le
    (integral_nonneg fun _ => sq_nonneg _)) _ ((hf.mul_left (2*a^2)).add (hg.mul_left (2*b^2)))
  intro i
  have he : (∫ z, (a*F i z + b*G i z)^2 ∂μ) ≤ (2*a^2)*(∫ z, F i z^2 ∂μ) +
      (2*b^2)*(∫ z, G i z^2 ∂μ) := by
    have h₁ := (hi i).integrable_sq.const_mul (2*a^2)
    have h₂ := (hj i).integrable_sq.const_mul (2*b^2)
    rw [← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂]
    exact integral_mono (((hi i).const_mul a).add ((hj i).const_mul b)).integrable_sq
      (h₁.add h₂) fun z => by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (a*F i z-b*G i z)]
  exact (mul_le_mul_of_nonneg_left he (RealMode.weight_pos hD i).le).trans_eq (by ring)

variable (h : StationarySolution P Y M a d ν A χ U V)
include h

omit [IsProbabilityMeasure P] in
theorem field_fisher (hD : 0 < D) :
    Fisher (P.map (Y.field zero_lt_one 0)) (weight D)
      (fun i x => coordinates H (-1) x i) := by
  have hs : (0:ℝ) < 1/2 := by norm_num
  have ht := mode_sum (h.moments _ hs) measurable_id (by norm_num) hD
  apply ht.congr
  intro i
  have hm (s : ℝ) : Measurable (fun x => (coordinates H s x i)^2) :=
    ((probe i).view_cont H s).measurable.pow_const _
  rw [integral_map (Y.measurable hs 0).aemeasurable (hm _).aestronglyMeasurable,
    integral_map (Y.measurable zero_lt_one 0).aemeasurable (hm _).aestronglyMeasurable]
  simp only [coordinates_eq,Y.consistent hs zero_lt_one _ (le_refl (0:ℝ))]

theorem correction_lp (i : RealMode) :
    Measurable (correction V a d A χ i) ∧
      AllLp (P.map (Y.field zero_lt_one 0)) (correction V a d A χ i) := by
  haveI := Measure.isProbabilityMeasure_map (Y.measurable zero_lt_one 0).aemeasurable (μ := P)
  have hx := (AllLp.const (-wickScale a d A)).mul (coord_lp h i)
  have hm := ((probe i).view_cont H (-1)).measurable
  unfold correction
  by_cases hc : χ = 0
  · rw [hc,show wickScale a d 0 = 0 by simp [wickScale]]
    simp only [zero_mul,add_zero]; exact ⟨measurable_const.mul hm,hx⟩
  have hv := (h.powers hc).2.1
  exact ⟨(measurable_const.mul hm).add (measurable_const.mul
    (((probe i).view_cont H _).measurable.comp hv.meas)),
    hx.add ((AllLp.const _).mul (hv.moments.polyPair hv.meas (probe i).support (probe i).z))⟩

omit [IsProbabilityMeasure P] in
theorem fisher (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) :
    Fisher (P.map (Y.field zero_lt_one 0)) (weight (wickScale a d ν)) (correction V a d A χ) := by
  have hD := Wick.scale_pos ha hd hν
  have hx := field_fisher h hD
  have hi (i) := coord_lp h i 2 (by norm_num)
  by_cases hc : χ = 0
  · have he : correction V a d A χ = fun i x => -wickScale a d A * coordinates H (-1) x i +
        0 * coordinates H (-1) x i := by
      funext i x
      simp [correction,hc,wickScale]
    rw [he]
    exact hx.linear hD hx hi hi _ _
  have hv := (h.powers hc).2.1
  have hy : Fisher (P.map (Y.field zero_lt_one 0)) (weight (wickScale a d ν))
      (fun i x => coordinates H (-(1/8)) (V x) i) :=
    mode_sum hv.moments hv.meas (by norm_num) hD
  exact hx.linear hD hy hi (fun i =>
    hv.moments.polyPair hv.meas (probe i).support (probe i).z _ (by norm_num)) _ _

end Kawasaki.Reversal
