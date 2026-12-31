import Kawasaki.AllTimeClasses
import Kawasaki.DistributionWindowLaw

/-! Definition def:martingale with Wick limits only as time L⁸ equivalence classes. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}
local instance : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩


def WickClass.values (Z : WickClass H W T) (v : W × ℝ) := Z v.1 v.2

structure WindowProblem (H : Cutoff ρ) (P : Measure W) (𝓕 : Filtration ℝ m)
    (D : ℝ → W → ClassicalDual) (M a d ν A χ T : ℝ) : Prop where
  adapted : ∀ t ∈ Icc 0 T, Measurable[𝓕 t] (D t)
  regular : ∀ s : ℝ, 0 < s → ∀ᵐ w ∂P, ∃ f : C(Window T,Little H (-s)),
    ∀ t, classical (fromLittle H s (f t)) = D t w
  mass : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, (D t w).real ∧ (D t w).eval (basis 0) = M
  equation : ∃ U V : WickClass H W T, (0 < χ →
    LimitsInTime P D (wickScale a d ν) T 2 U ∧ LimitsInTime P D (wickScale a d ν) T 3 V) ∧
    DualIdentities P 𝓕 D (WickClass.values V) a d ν A χ T

def MartingaleProblem (H : Cutoff ρ) (P : Measure W) (𝓕 : Filtration ℝ m)
    (D : ℝ → W → ClassicalDual) (M a d ν A χ : ℝ) : Prop :=
  ∀ T, 0 ≤ T → WindowProblem H P 𝓕 D M a d ν A χ T

omit [IsProbabilityMeasure P] in
theorem DistributionWindow.problem (h : DistributionWindow P 𝓕 D M a d ν A χ T G L)
    (hc : 0 ≤ χ) : WindowProblem H P 𝓕 D M a d ν A χ T := by
  refine ⟨h.adapted,h.regular,h.mass,asTimeLp (timeLaw T) 8 G,asTimeLp (timeLaw T) 8 L,
    fun hp => ⟨(h.wick hp).1.2.2,(h.wick hp).2.2.2⟩,h.identities.change_version ?_ hc⟩
  intro hp
  filter_upwards [(h.wick hp).2.2.1] with w hw
  simp only [WickClass.values,asTimeLp_eq hw]
  exact hw.coeFn_toLp.symm

theorem WindowProblem.realize (h : WindowProblem H P 𝓕 D M a d ν A χ T)
    (ht : 0 ≤ T) (hc : 0 ≤ χ) : ∃ G L : W × ℝ → Rough H,
      DistributionWindow P 𝓕 D M a d ν A χ T G L := by
  obtain ⟨U,V,hw,hi⟩ := h.equation
  rcases hc.eq_or_lt with h0 | hp
  · have hn : ¬ 0 < χ := h0.ge.not_gt
    exact ⟨0,0,h.adapted,h.regular,h.mass,fun hp => (hn hp).elim,
      hi.change_version (fun hp => (hn hp).elim) h0.le⟩
  obtain ⟨Y,he⟩ := regular_versions_on h.adapted h.regular ht
  have he' : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, Y.asDual t w = D t w := by
    filter_upwards [he] with w hw t hu
    rw [hw t hu.1,clipTime_eq hu]
  obtain ⟨G,_,hg⟩ := (hw hp).1.realize he'
  obtain ⟨L,hl,hl'⟩ := (hw hp).2.realize he'
  exact ⟨G,L,h.adapted,h.regular,h.mass,fun _ => ⟨hg,hl'⟩,
    hi.change_version (fun _ => hl) hp.le⟩

end Kawasaki

