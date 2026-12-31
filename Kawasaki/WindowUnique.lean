import Kawasaki.WindowDriver

/-! p:unique(i),(ii) on a single time window directly for the distribution-valued problem and unscaled Brownian paths. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}
    {W' : Type} [m' : MeasurableSpace W'] {R : Measure W'} [IsProbabilityMeasure R]
    {𝓖 : Filtration ℝ m'} {D' : ℝ → W' → ClassicalDual}
    {G' L' : W' × ℝ → Rough H} {B : RealMode → ℝ → W → ℝ} {B' : RealMode → ℝ → W' → ℝ}

local instance : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩


theorem WindowProblem.pathwise {𝓖 : Filtration ℝ m} {E : ℝ → W → ClassicalDual}
    (h : WindowProblem H P 𝓕 D M a d ν A χ T) (g : WindowProblem H P 𝓖 E M a d ν A χ T)
    (ht : 0 ≤ T) (hν : 0 < ν) (hc : 0 ≤ χ)
    (h0 : D 0 =ᵐ[P] E 0) (hn : WindowDriver H P D a d ν A χ T B)
    (hn' : WindowDriver H P E a d ν A χ T B) :
    ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, D t w = E t w := by
  obtain ⟨_,_,hD⟩ := h.realize ht hc
  obtain ⟨_,_,hE⟩ := g.realize ht hc
  apply hD.pathwise ht hE hν hc h0
  intro i t hu
  filter_upwards [hn.agree hD hc,hn'.agree hE hc] with w hw hw'
  exact (hw i t hu).symm.trans (hw' i t hu)

omit [IsProbabilityMeasure P] in
theorem WindowDriver.noise (hb : WindowDriver H P D a d ν A χ T B)
    (h : DistributionWindow P 𝓕 D M a d ν A χ T G L)
    (ha : 0 < a) (hd : 0 < d) (hc : 0 ≤ χ) :
    whitePaths T a d (DistributionWindow.coordinates D L ν A χ) =ᵐ[P]
      fun w i (t : Window T) => B i t w := by
  filter_upwards [hb.agree h hc] with w hw
  funext i t
  exact (congrArg ((OU.amplitude a d i)⁻¹ * ·) (hw i t t.property).symm).trans
    (inv_mul_cancel_left₀ (OU.amplitude_pos ha hd i).ne' _)

theorem WindowProblem.joint_law (h : WindowProblem H P 𝓕 D M a d ν A χ T)
    (g : WindowProblem H R 𝓖 D' M a d ν A χ T)
    (ht : 0 ≤ T) (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : 0 ≤ χ)
    (h0 : P.map (D 0) = R.map (D' 0)) (hn : WindowDriver H P D a d ν A χ T B)
    (hn' : WindowDriver H R D' a d ν A χ T B') :
    ∃ (Y : FieldVersions H W) (Z : FieldVersions H W'),
      (∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, Y.asDual t w = D t w) ∧
      (∀ᵐ w ∂R, ∀ t ∈ Icc 0 T, Z.asDual t w = D' t w) ∧
      (∀ s : ℝ, ∀ hs : 0 < s, P.map (Y.path hs T) = R.map (Z.path hs T)) ∧
      P.map (fun w => (Y.path rough_pos T w,fun i (t : Window T) => B i t w)) =
        R.map (fun w => (Z.path rough_pos T w,fun i (t : Window T) => B' i t w)) := by
  obtain ⟨_,_,hD⟩ := h.realize ht hc
  obtain ⟨_,_,hE⟩ := g.realize ht hc
  obtain ⟨Y,Z,hy,hz,hp,hl⟩ := hD.laws ht hE hν hc h0
  refine ⟨Y,Z,hy,hz,hp,(Measure.map_congr ?_).trans (hl.trans (Measure.map_congr ?_))⟩
  · filter_upwards [hn.noise hD ha hd hc] with w hw
    exact Prod.ext rfl hw.symm
  filter_upwards [hn'.noise hE ha hd hc] with w hw
  exact Prod.ext rfl hw

end Kawasaki

