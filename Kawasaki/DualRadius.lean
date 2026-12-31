import Kawasaki.StationaryTransfer
import Kawasaki.WindowProblem

/-! The real-radius version of e:solutionwick implies the integer version, and both limits agree for the processes of thm:main. -/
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

def dualCutAt (H : Cutoff ρ) (D : ℝ → W → ClassicalDual) (c : ℝ) (q : ℕ) (b : Bool)
    (R : ℝ) (y : W × ℝ) :=
  Chaos.powerAt H (-(1/8)) c q b R (classical.symm (D (max 0 y.2) y.1)).modes

omit m in
theorem dualCutAt_nat (H : Cutoff ρ) (D : ℝ → W → ClassicalDual) (c : ℝ) (q i : ℕ) :
    dualCutAt H D c q false i = dualCut H D c q i := by
  funext y
  rw [dualCutAt,Chaos.powerAt_nat,Chaos.power,Chaos.wickPoly,Chaos.smooth_truncation]
  rfl

theorem dualCutAt_eq (Y : FieldVersions H W) (c : ℝ) (q : ℕ) (b : Bool) (R : ℝ) :
    dualCutAt H Y.asDual c q b R = Wick.radiusCut H (1/8) c q b R ∘ Y.base := by
  funext y
  simp only [dualCutAt,FieldVersions.asDual,Function.comp_apply,Homeomorph.symm_apply_apply,
    modes_little H zero_le_one,FieldVersions.state,max_self,← max_assoc]
  rfl

def RealLimitsInTime (P : Measure W) (D : ℝ → W → ClassicalDual) (c T : ℝ)
    (q : ℕ) (b : Bool) (Z : WickClass H W T) : Prop :=
  TendstoInMeasure P (fun R => asTimeLp (timeLaw T) 8 (dualCutAt H D c q b R)) atTop Z

omit [IsProbabilityMeasure P] in
theorem RealLimitsInTime.natural {Z : WickClass H W T} (h : RealLimitsInTime P D c T q false Z) :
    LimitsInTime P D c T q Z := by
  unfold RealLimitsInTime at h
  simpa only [Function.comp_def,dualCutAt_nat] using h.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

omit [IsProbabilityMeasure P] in
theorem Wick.BothApproximations.dual {F : WickMap H} (h : Wick.BothApproximations P Y c q F)
    {Z : WickClass H W T} (hz : LimitsInTime P Y.asDual c T q Z) (b : Bool) :
    RealLimitsInTime P Y.asDual c T q b Z := by
  have hi (e : Bool) : RealLimitsInTime P Y.asDual c T q e
      (asTimeLp (timeLaw T) 8 (F ∘ Y.base)) := by
    unfold RealLimitsInTime
    simp only [dualCutAt_eq]
    exact (h T 8 (by norm_num)).2 e
  exact TendstoInMeasure.congr (fun _ => EventuallyEq.rfl)
    (tendstoInMeasure_ae_unique (hi false).natural hz) (hi b)

omit [IsProbabilityMeasure P] in
theorem WindowProblem.real_powers {U V : WickMap H}
    (h : WindowProblem H P 𝓕 Y.asDual M a d ν A χ T) (hc : 0 < χ)
    (hw : Wick.CutoffLimits P Y M (wickScale a d ν) U V) :
    ∃ G L : WickClass H W T, (∀ b, RealLimitsInTime P Y.asDual (wickScale a d ν) T 2 b G ∧
      RealLimitsInTime P Y.asDual (wickScale a d ν) T 3 b L) ∧
      DualIdentities P 𝓕 Y.asDual (WickClass.values L) a d ν A χ T := by
  obtain ⟨G,L,hf,he⟩ := h.equation
  exact ⟨G,L,fun b => ⟨hw.2.1.dual (hf hc).1 b,hw.2.2.dual (hf hc).2 b⟩,he⟩

end Kawasaki

