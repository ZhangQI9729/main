import Kawasaki.WeightedPower

/-! Integral Minkowski inequality by duality. The outer majorant may
be unbounded and the two finite measures need no normalisation. -/
open MeasureTheory Real Filter
noncomputable section
namespace Kawasaki
variable {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    {μ : Measure Ω} {τ : Measure D} [IsFiniteMeasure μ] [IsFiniteMeasure τ]
    {Y : Ω → D → ℝ} {H : D → ℝ} {K q : ℝ}

theorem mixed_integral (hm : Measurable (Function.uncurry Y))
    (hy : ∀ w d, 0 ≤ Y w d) (hb : ∀ w d, Y w d ≤ K)
    (hi : Integrable H τ) (hq : 1 ≤ q)
    (he : ∀ᵐ d ∂τ, (∫ w, (Y w d)^q ∂μ)^q⁻¹ ≤ H d) :
    (∫ w, (∫ d, Y w d ∂τ)^q ∂μ) ≤ (∫ d, H d ∂τ)^q := by
  have hiY : Integrable (Function.uncurry Y) (μ.prod τ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable K (ae_of_all _ fun z => ?_)
    change ‖Y z.1 z.2‖ ≤ K
    rw [Real.norm_of_nonneg (hy _ _)]
    exact hb _ _
  rcases hq.eq_or_lt with h|h
  · subst q
    simp only [inv_one,rpow_one] at he ⊢
    rw [integral_integral_swap hiY]
    exact integral_mono_ae hiY.integral_prod_right hi he
  let A (w : Ω) := ∫ d, Y w d ∂τ
  let R := ∫ w, A w ^ q ∂μ
  have hA (w : Ω) : 0 ≤ A w := integral_nonneg (hy w)
  have hR : 0 ≤ R := integral_nonneg fun w => rpow_nonneg (hA w) _
  have hH : 0 ≤ ∫ d, H d ∂τ := integral_nonneg_of_ae
    (he.mono fun d hd => (rpow_nonneg (integral_nonneg fun w =>
      rpow_nonneg (hy w d) q) _).trans hd)
  change R ≤ _
  rcases hR.eq_or_lt with h0|h0
  · rw [← h0]; exact rpow_nonneg hH _
  have hmA : Measurable A := hm.stronglyMeasurable.integral_prod_right.measurable
  let Z (w : Ω) := A w ^ (q-1)
  have hmZ : Measurable Z := hmA.pow_const _
  have hbZ (w : Ω) : ‖Z w‖ ≤ (∫ _ : D, K ∂τ)^(q-1) := by
    rw [Real.norm_of_nonneg (rpow_nonneg (hA w) _)]
    exact rpow_le_rpow (hA w) (integral_mono_of_nonneg (ae_of_all _ (hy w))
      (integrable_const K) (ae_of_all _ (hb w))) (sub_nonneg.mpr hq)
  have hiZ : Integrable (Function.uncurry fun w d => Y w d * Z w) (μ.prod τ) :=
    hiY.mul_bdd (hmZ.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun z => hbZ z.1)
  have hpq := HolderConjugate.conjExponent h
  have hv : (∫ w, Z w ^ q.conjExponent ∂μ) = R := by
    apply integral_congr_ae
    filter_upwards with w
    dsimp [Z]
    rw [← rpow_mul (hA w),hpq.sub_one_mul_conj]
  have hu : ∀ᵐ d ∂τ, (∫ w, Y w d * Z w ∂μ) ≤ H d * R^(1 / q.conjExponent) := by
    filter_upwards [he] with d hd
    have h1 : MemLp (fun w => Y w d) (ENNReal.ofReal q) μ := by
      refine MemLp.of_bound hm.of_uncurry_right.aestronglyMeasurable K
        (ae_of_all _ fun w => ?_)
      rw [Real.norm_of_nonneg (hy _ _)]
      exact hb _ _
    have h2 : MemLp Z (ENNReal.ofReal q.conjExponent) μ :=
      MemLp.of_bound hmZ.aestronglyMeasurable _ (ae_of_all _ hbZ)
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ fun w => hy w d)
      (ae_of_all _ fun w => rpow_nonneg (hA w) _) h1 h2
    rw [hv,one_div] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hd (rpow_nonneg hR _))
  have hi' := integral_mono_ae hiZ.integral_prod_right (hi.mul_const _) hu
  change (∫ d, ∫ w, Y w d * Z w ∂μ ∂τ) ≤ (∫ d, H d * R^(1 / q.conjExponent) ∂τ) at hi'
  rw [← integral_integral_swap hiZ,integral_mul_const] at hi'
  have hle : R ≤ (∫ d, H d ∂τ) * R^(1 / q.conjExponent) := by
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hi'
    filter_upwards with w
    rw [integral_mul_const,mul_comm]
    exact (power_times_self (hA w) hq).symm
  have hs : R^q⁻¹ ≤ ∫ d, H d ∂τ := by
    apply le_of_mul_le_mul_right _ (show 0 < R^(1 / q.conjExponent) by positivity)
    rw [one_div,← rpow_add h0,hpq.inv_add_inv_eq_one,rpow_one]
    rwa [one_div] at hle
  simpa only [rpow_inv_rpow hR (by linarith : q ≠ 0)] using
    rpow_le_rpow (rpow_nonneg hR _) hs (by linarith : 0 ≤ q)

end Kawasaki
