import Kawasaki.ReversalSmooth
import Kawasaki.ReversalTestLimit

/-! Limit of the directional score at arbitrary real cutoff radius for either regularization. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M s K : ℝ} {z : Spectrum}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}

theorem price_tail (H : Cutoff ρ) (φ : TorusDist.Test) (b : Bool) :
    Tendsto (fun R => testPrice (tailTest ρ φ b R)) atTop (𝓝 0) := by
  have hs : Summable (fun k => (1+freqLen k)^3 * ‖fourierT φ.val k‖) := by
    simpa using φ.property.rapid.weighted 3
  let f R k := (1+freqLen k)^3 * ‖fourierT (tailTest ρ φ b R).val k‖
  have ht (k) : Tendsto (fun R => f R k) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tailTest_zero (H := H) φ b k] with R hR
    simp [f,hR]
  have hb : ∀ᶠ R in atTop, ∀ k, ‖f R k‖ ≤ (1+freqLen k)^3 * ‖fourierT φ.val k‖ := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR k
    have := freqLen_nonneg k
    unfold f
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (tailTest_le (H := H) φ b hR k) (by positivity)
  simpa only [f,testPrice,tsum_zero] using
    tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℝ)) hs ht hb

theorem direction_real (h : StationarySolution P Y M a d ν A χ U V) (hc : χ ≠ 0)
    (φ : TorusDist.Test) (b : Bool) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun R => ∫ x, ‖direction V a d ν A χ (filterTest ρ φ b R) x -
        direction V a d ν A χ φ x‖^p ∂P.map (Y.field zero_lt_one 0)) atTop (𝓝 0) := by
  haveI := Measure.isProbabilityMeasure_map (μ := P) (Y.measurable zero_lt_one 0).aemeasurable
  have hm (R x) : direction V a d ν A χ (filterTest ρ φ b R) x - direction V a d ν A χ φ x =
      direction V a d ν A χ (tailTest ρ φ b R) x := by
    simp [direction,tailTest,TorusDist.subtract,TorusDist.action_add,TorusDist.action_smul,
      sub_eq_add_neg]
  simp_rw [hm]
  have hi := (scoreSize_lp h hc).norm_rpow (zero_le_one.trans hp)
  have ht := price_tail H φ b
  have hp' := zero_lt_one.trans_le hp
  conv_rhs => rw [← integral_zero (μ := P.map (Y.field zero_lt_one 0)) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards with R
    exact ((direction_meas (h.powers hc).2.1.meas a d ν A χ _).norm.pow_const p).aestronglyMeasurable
  · filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with R hR
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp'.le
    exact (direction_bound _ _ _ _ _ _ _ _).trans
      ((mul_le_of_le_one_right (by unfold scoreSize; positivity) hR).trans (le_abs_self _))
  refine ae_of_all _ fun x => ?_
  have hz := ht.const_mul (scoreSize V a d ν A χ x)
  rw [mul_zero] at hz
  have hl := squeeze_zero (fun R => norm_nonneg (direction V a d ν A χ (tailTest ρ φ b R) x))
    (fun R => direction_bound _ _ _ _ _ _ _ _) hz
  simpa only [Real.zero_rpow hp'.ne'] using hl.rpow_const (Or.inr hp'.le)

end Kawasaki.Reversal

