import Kawasaki.SecondBound

/-! Convergence of expectations via a deterministic clipping error. -/
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Kawasaki
variable {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {Y : W → ℝ} {R C : ℝ}

def clipValue (R x : ℝ) := max (-R) (min R x)

theorem clip_bound (hr : 0 < R) (x : ℝ) : ‖clipValue R x‖ ≤ R := by
  rw [clipValue,Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_error (hr : 0 < R) (x : ℝ) : |x-clipValue R x| ≤ x^2/R := by
  rw [clipValue,le_div_iff₀ hr]
  rcases le_total x R with hx|hx
  · rw [min_eq_right hx]
    rcases le_total (-R) x with h|h
    · simp [max_eq_right h,sq_nonneg]
    rw [max_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : x ≤ 0) (show x+R ≤ 0 by linarith)]
  rw [min_eq_left hx,max_eq_right (by linarith : -R ≤ R),abs_of_nonneg (sub_nonneg.mpr hx)]
  nlinarith [mul_nonneg (hr.le.trans hx) (sub_nonneg.mpr hx)]

def clipTest (hr : 0 < R) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨clipValue R,continuous_const.max (continuous_const.min continuous_id)⟩ (2*R)
    (fun x y => (dist_le_norm_add_norm _ _).trans
      (by change ‖clipValue R x‖ + ‖clipValue R y‖ ≤ 2*R; linarith [clip_bound hr x,clip_bound hr y]))

theorem clip_mean (hr : 0 < R) (hm : Measurable Y)
    (hi : Integrable (fun w => (Y w)^2) P) (hu : (∫ w, (Y w)^2 ∂P) ≤ C) :
    dist (∫ w, Y w ∂P) (∫ w, clipTest hr (Y w) ∂P) ≤ C/R := by
  have hc : Integrable (fun w => clipTest hr (Y w)) P :=
    Integrable.of_bound ((clipTest hr).continuous.measurable.comp hm).aestronglyMeasurable R
      (ae_of_all _ fun _ => clip_bound hr _)
  rw [Real.dist_eq,← integral_sub (square_integrable hm hi) hc]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono ((square_integrable hm hi).sub hc).abs (hi.div_const R)
    (fun _ => clip_error hr _)).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right hu hr.le

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, Ω n → ℝ}

theorem WeakLimit.mean (h : WeakLimit μ X P Y) (hb : SecondBound μ X) :
    Tendsto (fun n => ∫ w, X n w ∂μ n) atTop (𝓝 (∫ w, Y w ∂P)) := by
  obtain ⟨B,hu⟩ := hb
  obtain ⟨hi,he⟩ := h.moment (continuous_id.pow 2) (fun _ => sq_nonneg _) hu
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  have ht : Tendsto (fun r : ℝ => B/r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨R,hr,hR⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hp))).exists
  filter_upwards [hu,Metric.tendsto_nhds.mp (h.integral (clipTest hr)) _ hp] with n hn hn'
  have h1 := (clip_mean hr (h.meas n) hn.1 hn.2).trans_lt hR
  have h2 := (clip_mean hr h.limit hi he).trans_lt hR
  rw [dist_comm] at h2
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add h1 hn') h2).trans_eq (by ring))

end Kawasaki
