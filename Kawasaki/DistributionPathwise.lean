import Kawasaki.DistributionCoordinates

/-! Pathwise uniqueness for arbitrary distribution-valued solutions driven by the same noise. -/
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

namespace DistributionSolution
variable (h : DistributionSolution P 𝓕 D M a d ν A χ G L)
include h

theorem pathwise {𝓖 : Filtration ℝ m} {E : ℝ → W → ClassicalDual} {U V : W × ℝ → Rough H}
    (g : DistributionSolution P 𝓖 E M a d ν A χ U V) (hν : 0 < ν) (hc : 0 ≤ χ)
    (h0 : D 0 =ᵐ[P] E 0) (hn : DistributionNoise P D L a d ν A χ B)
    (hn' : DistributionNoise P E V a d ν A χ B) :
    ∀ᵐ w ∂P, ∀ t, 0 ≤ t → D t w = E t w := by
  obtain ⟨Y,he,hy⟩ := h.lift hc
  obtain ⟨Z,hf,hz⟩ := g.lift hc
  have hi : Y.initial =ᵐ[P] Z.initial := by
    rw [← Y.modes_dist,← Z.modes_dist]
    filter_upwards [he,hf,h0] with w hw hw' hi
    simp only [Function.comp_apply,← FieldVersions.dual_zero,hw _ le_rfl,hw' _ le_rfl,hi]
  have heq := hy.pathwise hz hν hi (B := B)
    (fun i t ht => (hn.coordinates he hy).mono fun _ hw => hw i t ht)
    (fun i t ht => (hn'.coordinates hf hz).mono fun _ hw => hw i t ht)
  filter_upwards [he,hf,heq] with w hw hw' he' t ht
  rw [← hw t ht,← hw' t ht,← Y.from_asDual zero_lt_one ht w,← Z.from_asDual zero_lt_one ht w,
    he' t ht 1 zero_lt_one]

omit [IsProbabilityMeasure P] in
theorem initial (he : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → Y.asDual t w = D t w) :
    P.map Y.initialDist = (P.map (D 0)).map classical.symm := by
  rw [Measure.map_map classical.symm.continuous.measurable
    ((h.adapted 0 le_rfl).mono (𝓕.le 0) le_rfl)]
  apply Measure.map_congr
  filter_upwards [he] with w hw
  simp only [Function.comp_apply,← hw 0 le_rfl,Y.dual_zero]

theorem path_laws (g : DistributionSolution R 𝓖 D' M a d ν A χ G' L')
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : 0 ≤ χ)
    (h0 : P.map (D 0) = R.map (D' 0)) :
    ∃ (Y : FieldVersions H W) (Z : FieldVersions H W'),
      (∀ᵐ w ∂P, ∀ t, 0 ≤ t → Y.asDual t w = D t w) ∧
      (∀ᵐ w ∂R, ∀ t, 0 ≤ t → Z.asDual t w = D' t w) ∧
      ∀ s : ℝ, ∀ hs : 0 < s, ∀ T, 0 ≤ T → P.map (Y.path hs T) = R.map (Z.path hs T) := by
  obtain ⟨Y,he,hy⟩ := h.lift hc
  obtain ⟨Z,hf,hz⟩ := g.lift hc
  have hi : P.map Y.initialDist = R.map Z.initialDist := by rw [h.initial he,g.initial hf,h0]
  exact ⟨Y,Z,he,hf,((hy.unique ha hd hν).law hz hi).1⟩

end DistributionSolution

end Kawasaki

