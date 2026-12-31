import Kawasaki.RealTimeClass

/-! Definition def:martingale with J tending to infinity in ℝ, equivalent on every finite time window. -/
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

theorem window_problem_real (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (ht : 0 ≤ T) :
    WindowProblem H P 𝓕 D M a d ν A χ T ↔
    (∀ t ∈ Icc 0 T, Measurable[𝓕 t] (D t)) ∧
    (∀ s : ℝ, 0 < s → ∀ᵐ w ∂P, ∃ f : C(Window T,Little H (-s)),
      ∀ t, classical (fromLittle H s (f t)) = D t w) ∧
    (∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, (D t w).real ∧ (D t w).eval (basis 0) = M) ∧
    ∃ U V : WickClass H W T, (0 < χ →
      RealLimitsInTime P D (wickScale a d ν) T 2 false U ∧
      RealLimitsInTime P D (wickScale a d ν) T 3 false V) ∧
      DualIdentities P 𝓕 D (WickClass.values V) a d ν A χ T := by
  constructor
  · rintro ⟨had,hr,hm,U,V,hw,he⟩
    have hc := scale_pos ha hd hν
    exact ⟨had,hr,hm,U,V,fun hχ =>
      ⟨(hw hχ).1.smooth_real hc (by norm_num) ht had hr hm,
       (hw hχ).2.smooth_real hc le_rfl ht had hr hm⟩,he⟩
  rintro ⟨had,hr,hm,U,V,hw,he⟩
  exact ⟨had,hr,hm,U,V,fun hχ => ⟨(hw hχ).1.natural,(hw hχ).2.natural⟩,he⟩

end Kawasaki

