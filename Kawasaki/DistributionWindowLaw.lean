import Kawasaki.DistributionWindowLift
import Kawasaki.WindowJoint

/-! Pathwise and joint uniqueness of a weak-dual solution on a single interval. -/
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

namespace DistributionWindow
variable (h : DistributionWindow P 𝓕 D M a d ν A χ T G L) (ht : 0 ≤ T)
include h ht

theorem pathwise {𝓖 : Filtration ℝ m} {E : ℝ → W → ClassicalDual} {U V : W × ℝ → Rough H}
    (g : DistributionWindow P 𝓖 E M a d ν A χ T U V) (hν : 0 < ν) (hc : 0 ≤ χ)
    (h0 : D 0 =ᵐ[P] E 0)
    (hn : ∀ i t, t ∈ Icc 0 T → (probe i).distributionMP ν A χ D L t =ᵐ[P]
      (probe i).distributionMP ν A χ E V t) :
    ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, D t w = E t w := by
  obtain ⟨Y,he,hy,hn₁⟩ := h.lift ht hc
  obtain ⟨Z,hf,hz,hn₂⟩ := g.lift ht hc
  have hi : Y.initial =ᵐ[P] Z.initial := by
    rw [← Y.modes_dist,← Z.modes_dist]
    filter_upwards [he,hf,h0] with w hw hw' hi
    have hu : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht⟩
    simp only [Function.comp_apply,← FieldVersions.dual_zero,hw _ hu,hw' _ hu,hi]
  have heq := hy.pathwise ht hz hν hi (by
    intro i t hu
    filter_upwards [hn i t hu,hn₁,hn₂] with w hw hx hz
    exact (hx _ _ hu).symm.trans (hw.trans (hz _ _ hu)))
  filter_upwards [he,hf,heq] with w hw hw' he' t hu
  rw [← hw t hu,← hw' t hu,← Y.from_asDual zero_lt_one hu.1 w,← Z.from_asDual zero_lt_one hu.1 w,
    he' t hu 1 zero_lt_one]

omit [IsProbabilityMeasure P] in
theorem initial (he : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, Y.asDual t w = D t w) :
    P.map Y.initial = (P.map (D 0)).map (modes ∘ classical.symm) := by
  have hu : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht⟩
  rw [Measure.map_map (modes_cont.measurable.comp classical.symm.continuous.measurable)
    ((h.adapted 0 hu).mono (𝓕.le 0) le_rfl),← Y.modes_dist]
  apply Measure.map_congr
  filter_upwards [he] with w hw
  simp only [Function.comp_apply,← hw 0 hu,Y.dual_zero]

def coordinates (D : ℝ → W → ClassicalDual) (L : W × ℝ → Rough H)
    (ν A χ : ℝ) (i : RealMode) := (probe i).distributionMP ν A χ D L

theorem laws (g : DistributionWindow R 𝓖 D' M a d ν A χ T G' L')
    (hν : 0 < ν) (hc : 0 ≤ χ) (h0 : P.map (D 0) = R.map (D' 0)) :
    ∃ (Y : FieldVersions H W) (Z : FieldVersions H W'),
      (∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, Y.asDual t w = D t w) ∧
      (∀ᵐ w ∂R, ∀ t ∈ Icc 0 T, Z.asDual t w = D' t w) ∧
      (∀ s : ℝ, ∀ hs : 0 < s, P.map (Y.path hs T) = R.map (Z.path hs T)) ∧
      P.map (fun w => (Y.path rough_pos T w,whitePaths T a d (coordinates D L ν A χ) w)) =
        R.map (fun w => (Z.path rough_pos T w,whitePaths T a d (coordinates D' L' ν A χ) w)) := by
  obtain ⟨Y,he,hy,hn₁⟩ := h.lift ht hc
  obtain ⟨Z,hf,hz,hn₂⟩ := g.lift ht hc
  have hi : P.map Y.initial = R.map Z.initial := by rw [h.initial ht he,g.initial ht hf,h0]
  exact ⟨Y,Z,he,hf,fun _ hs => hy.same_path hz ht hν hi hs,
    hy.joint_law hz ht hν hi (hn₁.mono fun _ hw i => hw (probe i))
      (hn₂.mono fun _ hw i => hw (probe i))⟩

end DistributionWindow

end Kawasaki

