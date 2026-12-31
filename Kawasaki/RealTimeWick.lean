import Kawasaki.DualRadius
import Kawasaki.TimeDistance
import Kawasaki.RadiusBesovStep

/-! Equivalence of integer and real smooth cutoffs over a window, with no moment or stationarity condition. -/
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

theorem FieldVersions.radius_lp (Y : FieldVersions H W) (c : ℝ) (q : ℕ) (R T : ℝ) (w : W) :
    MemLp (fun t => (radiusCut H (1/8) c q false R ∘ Y.base) (w,t)) 8 (timeLaw T) :=
  time_cont_lp (((Chaos.powerAt_cont _ _ _ _ _ _).comp (continuous_pi (coeff_cont _ _))).comp
    (Y.state_cont zero_lt_one w)).continuousOn T

theorem LimitsInTime.real_field {Z : WickClass H W T}
    (hz : LimitsInTime P Y.asDual c T q Z) (hc : 0 < c) (hq : q ≤ 3)
    (hr : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, RealSpectrum (coeff H (-1) (Y.base (w,t)))) :
    RealLimitsInTime P Y.asDual c T q false Z := by
  let G (R : ℝ) := radiusCut H (1/8) c q false R ∘ Y.base
  have hm (R : ℝ) : Measurable (G R) :=
    (radius_meas _ _ _ _ _ _).comp (Y.joint _)
  have hi (R : ℝ) (w : W) : MemLp (fun t => G R (w,t)) 8 (timeLaw T) :=
    Y.radius_lp c q R T w
  have he : TendstoInMeasure P (fun i : ℕ => asTimeLp (timeLaw T) 8 (G i)) atTop Z := by
    simpa only [LimitsInTime,← dualCutAt_nat,dualCutAt_eq,G] using hz
  unfold RealLimitsInTime
  simp only [dualCutAt_eq]
  intro ε hε
  apply Chaos.tendsto_of_unitRadii
  intro r hr'
  suffices TendstoInMeasure P (fun i => asTimeLp (timeLaw T) 8 (G (r i))) atTop Z from
    this ε hε
  apply time_distance (by norm_num) (fun i => hm i) (fun i => hm (r i))
    (fun i => hi i) (fun i => hi (r i)) he
  obtain ⟨B,hB,hb⟩ := H.radius_besov_step hc
  have hs : (0:ℝ) < 1/12 := by norm_num
  filter_upwards [hr] with w hw
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 T) (Y.state_cont hs w).continuousOn
  refine ⟨fun i => (i:ℝ)^(-(1/4):ℝ)*(B*(1+C)^3),?_,?_⟩
  · have hh := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp
      tendsto_natCast_atTop_atTop).mul_const (B*(1+C)^3)
    rwa [zero_mul] at hh
  filter_upwards [eventually_ge_atTop 1] with i hi'
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ha := Ioc_subset_Icc_self ht
  have hx := congrFun (Y.state_consistent zero_lt_one hs t) w
  have hx' := hw t ha
  simp only [G,Function.comp_apply,radiusCut,FieldVersions.base] at hx hx' ⊢
  rw [hx] at hx' ⊢
  exact (hb i (r i) hi' (hr' i).1 (hr' i).2 q hq _ hx').trans (by gcongr; exact hC _ ha)

end Kawasaki

