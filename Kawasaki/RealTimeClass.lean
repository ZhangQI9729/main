import Kawasaki.RealTimeWick

/-! Real-radius smooth Wick limits on an arbitrary adapted distribution process. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual} {q : ℕ} {c : ℝ}
local instance : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩

open Wick

omit [IsProbabilityMeasure P] in
theorem dualCutAt_transfer (he : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, Y.asDual t w = D t w)
    (c : ℝ) (q : ℕ) (R : ℝ) :
    asTimeLp (timeLaw T) 8 (dualCutAt H D c q false R) =ᵐ[P]
      asTimeLp (timeLaw T) 8 (dualCutAt H Y.asDual c q false R) := by
  filter_upwards [he] with w hw
  have hi : MemLp (fun t => dualCutAt H Y.asDual c q false R (w,t)) 8 (timeLaw T) := by
    rw [dualCutAt_eq]
    exact Y.radius_lp c q R T w
  have hx : (fun t => dualCutAt H D c q false R (w,t)) =ᵐ[timeLaw T]
      (fun t => dualCutAt H Y.asDual c q false R (w,t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [dualCutAt,max_eq_right ht.1.le,hw t (Ioc_subset_Icc_self ht)]
  have hj := MemLp.ae_eq hx.symm hi
  rw [asTimeLp_eq hj,asTimeLp_eq hi]
  exact Lp.ext (hj.coeFn_toLp.trans (hx.trans hi.coeFn_toLp.symm))

theorem LimitsInTime.smooth_real {Z : WickClass H W T}
    (hz : LimitsInTime P D c T q Z) (hc : 0 < c) (hq : q ≤ 3) (ht : 0 ≤ T)
    (ha : ∀ t ∈ Icc 0 T, Measurable[𝓕 t] (D t))
    (hr : ∀ s : ℝ, 0 < s → ∀ᵐ w ∂P, ∃ f : C(Window T,Little H (-s)),
      ∀ t, classical (fromLittle H s (f t)) = D t w)
    (hm : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, (D t w).real ∧ (D t w).eval (basis 0) = M) :
    RealLimitsInTime P D c T q false Z := by
  obtain ⟨Y,he⟩ := regular_versions_on ha hr ht
  have he' : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, Y.asDual t w = D t w := by
    filter_upwards [he] with w hw t hu
    rw [hw _ hu.1,clipTime_eq hu]
  have hy := Y.mass_of_dual (D := fun t => D (clipTime T t)) he
    (hm.mono fun _ hw t _ => hw _ (clipTime_mem ht t))
  have hr' : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, RealSpectrum (coeff H (-1) (Y.base (w,t))) :=
    hy.mono fun _ h t _ => (h _ (le_max_left 0 t) _ zero_lt_one).2
  have hf : LimitsInTime P Y.asDual c T q Z :=
    TendstoInMeasure.congr (fun i => by
      rw [← dualCutAt_nat,← dualCutAt_nat]
      exact dualCutAt_transfer he' _ _ _) EventuallyEq.rfl hz
  exact TendstoInMeasure.congr (fun R => (dualCutAt_transfer he' _ _ R).symm)
    EventuallyEq.rfl (hf.real_field hc hq hr')

end Kawasaki

