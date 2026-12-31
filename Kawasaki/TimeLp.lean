import Kawasaki.WickTime

/-! Convergence in probability as random variables in the actual
Bochner Lᵖ space of time functions. -/
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω L E : Type*} [MeasurableSpace Ω] [MeasurableSpace L] [NormedAddCommGroup E]
    {P : Measure Ω} [IsFiniteMeasure P] {τ : Measure L} [IsFiniteMeasure τ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : ℕ → Ω × L → E} {G : Ω × L → E}

def asTimeLp (τ : Measure L) (p : ℝ≥0∞) (G : Ω × L → E) (w : Ω) : Lp E p τ := by
  classical
  exact if h : MemLp (fun t => G (w,t)) p τ then h.toLp _ else 0

omit [MeasurableSpace Ω] [IsFiniteMeasure τ] [Fact (1 ≤ p)] in
theorem asTimeLp_eq {w : Ω} (h : MemLp (fun t => G (w,t)) p τ) :
    asTimeLp τ p G w = h.toLp _ := by simp [asTimeLp,h]

omit [MeasurableSpace Ω] in
theorem timeLp_dist {w : Ω} {H : Ω × L → E} (hp : p ≠ ∞)
    (hH : MemLp (fun t => H (w,t)) p τ) (hG : MemLp (fun t => G (w,t)) p τ) :
    dist (asTimeLp τ p H w) (asTimeLp τ p G w) ^ p.toReal =
      ∫ t, ‖H (w,t)-G (w,t)‖ ^ p.toReal ∂τ := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  rw [asTimeLp_eq hH,asTimeLp_eq hG,Lp.dist_edist,Lp.edist_toLp_toLp,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0.ne' hp,← ENNReal.toReal_rpow,one_div,
    Real.rpow_inv_rpow ENNReal.toReal_nonneg (ENNReal.toReal_pos hp0.ne' hp).ne',
    integral_eq_lintegral_of_nonneg_ae (f := fun t => ‖H (w,t)-G (w,t)‖ ^ p.toReal) (Eventually.of_forall fun _ => by positivity)
      (hH.sub hG).integrable_norm_rpow'.aestronglyMeasurable]
  simp only [Pi.sub_apply,← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg,
    ofReal_norm_eq_enorm]

theorem to_timeLp_probability (hp : p ≠ ∞)
    (hf : ∀ n, ∀ᵐ w ∂P, MemLp (fun t => F n (w,t)) p τ)
    (hg : ∀ᵐ w ∂P, MemLp (fun t => G (w,t)) p τ)
    (hi : ∀ n, Integrable (fun y => ‖F n y-G y‖ ^ p.toReal) (P.prod τ))
    (hl : Tendsto (fun n => ∫ w, ∫ t, ‖F n (w,t)-G (w,t)‖ ^ p.toReal ∂τ ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n => asTimeLp τ p (F n)) atTop (asTimeLp τ p G) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hs := ENNReal.tendsto_ofReal (hl.div_const (ε^p.toReal))
  rw [zero_div,ENNReal.ofReal_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => zero_le _) (fun n => ?_)
  let U w := ∫ t, ‖F n (w,t)-G (w,t)‖ ^ p.toReal ∂τ
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun w => show 0 ≤ U w from integral_nonneg fun _ => by positivity)
    (hi n).integral_prod_left (ε^p.toReal)
  apply le_trans _ (ENNReal.ofReal_le_ofReal ((le_div_iff₀' (by positivity :
    0 < ε ^ p.toReal)).mpr hm))
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply measure_mono_ae
  filter_upwards [hf n,hg] with w hw hw'
  intro hx
  exact (Real.rpow_le_rpow hε.le hx ENNReal.toReal_nonneg).trans_eq (timeLp_dist hp hw hw')

end Kawasaki
