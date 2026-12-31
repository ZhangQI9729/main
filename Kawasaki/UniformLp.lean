import Kawasaki.UniformPath

/-! Lp convergence of the actual suprema of the truncation errors over all real times up to T. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    {M : ℝ → Ω → ℝ} {U : ℝ → ℝ → Ω → ℝ} {w : Ω} {t a T C : ℝ}
variable {F G : ℝ → Ω → ℝ} {X Y : ℝ → ℝ → Ω → ℝ} {q : ℝ}

theorem eLp_vanish [IsFiniteMeasure μ] {f : ℝ → Ω → ℝ} {Z : Ω → ℝ}
    (hz : AllLp μ Z) (hm : ∀ a ≤ T, AEStronglyMeasurable (f a) μ)
    (hb : ∀ᵐ w ∂μ, ∀ a ≤ T, |f a w| ≤ Z w)
    (he : ∀ᵐ w ∂μ, Tendsto (fun a => f a w) atBot (𝓝 0)) (hq : 0 < q) :
    (∀ a ≤ T, AllLp μ (f a)) ∧
    Tendsto (fun a => eLpNorm (f a) (ENNReal.ofReal q) μ) atBot (𝓝 0) := by
  have hi (a : ℝ) (ha : a ≤ T) : AllLp μ (f a) :=
    fun p hp => (past_dominate (hz p hp) (hm a ha) (hb.mono fun _ hw => hw _ ha)).1
  refine ⟨hi,?_⟩
  have hl : Tendsto (fun a => ∫ w, ‖f a w‖^q ∂μ) atBot (𝓝 (∫ _w, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖Z w‖^q)
      ((eventually_le_atBot T).mono fun a ha =>
        ((hm a ha).norm.aemeasurable.pow_const q).aestronglyMeasurable)
      ((eventually_le_atBot T).mono fun a ha => ?_) (hz.norm_rpow hq.le) ?_
    · filter_upwards [hb] with w hw
      rw [norm_of_nonneg (by positivity : 0 ≤ ‖f a w‖^q)]
      apply rpow_le_rpow (norm_nonneg _) _ hq.le
      rw [norm_eq_abs,norm_eq_abs]
      exact (hw a ha).trans (le_abs_self _)
    filter_upwards [he] with w hw
    simpa only [norm_zero,zero_rpow hq.ne'] using hw.norm.rpow_const (p := q) (.inr hq.le)
  rw [integral_zero] at hl
  have ht := ENNReal.tendsto_ofReal (hl.rpow_const (.inr (inv_nonneg.mpr hq.le)))
  rw [zero_rpow (inv_pos.mpr hq).ne',ENNReal.ofReal_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_le_atBot T] with a ha
  rw [← ofReal_lpNorm (hi a ha _ ENNReal.ofReal_ne_top),
    lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by finiteness) (hm _ ha),
    ENNReal.toReal_ofReal hq.le]

theorem UniformPast.lp [IsFiniteMeasure μ] (h : UniformPast μ T X F)
    (hm : ∀ a t, AEStronglyMeasurable (X a t) μ)
    (hr : ∀ a t w, ContinuousWithinAt (fun r => X a r w) (Set.Ici t) t) (hq : 0 < q) :
    let E a := pastPeak (X a - F) T
    (∀ a ≤ T, AllLp μ (E a)) ∧
    Tendsto (fun a => eLpNorm (E a) (ENNReal.ofReal q) μ) atBot (𝓝 0) := by
  intro E
  have hv {t : ℝ} (ht : t ≤ T) := h.time hm ht
  have hc := h.right hr
  obtain ⟨Z,hi,he⟩ := h
  have hb : ∀ᵐ w ∂μ, ∀ a ≤ T, PastBounded (X a - F) T w ∧ |E a w| ≤ Z w := by
    filter_upwards [he] with w hw a ha
    obtain ⟨D,_,hd⟩ := hw.2
    have hu : PastBounded (X a - F) T w := ⟨_,(hd a ha).2⟩
    refine ⟨hu,?_⟩
    rw [abs_of_nonneg hu.nonneg]
    exact (pastPeak_le (hd a ha).2).trans (hd _ ha).1
  apply eLp_vanish hi (T := T) _ (hb.mono fun _ hw a ha => (hw a ha).2) _ hq
  · intro a ha
    exact pastPeak_measurable (fun t ht => (hm a t).sub (hv ht))
      (hb.mono fun _ hw => (hw a ha).1)
      (hc.mono fun w hw t ht => (hr a t w).sub (hw t ht))
  filter_upwards [he,hb] with w hw hw'
  obtain ⟨D,hd,hu⟩ := hw.2
  exact squeeze_zero' ((eventually_le_atBot T).mono fun a ha => (hw' a ha).1.nonneg)
    ((eventually_le_atBot T).mono fun a ha => pastPeak_le (hu a ha).2) hd

end Kawasaki

