import Kawasaki.ProblemDriver

/-! The full uniqueness statement in terms of the classical dual and the original interval-by-interval problem. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}

structure UniqueProblem (H : Cutoff ρ) (P : Measure W) (𝓕 : Filtration ℝ m)
    (D : ℝ → W → ClassicalDual) (M a d ν A χ : ℝ) : Prop where
  solution : MartingaleProblem H P 𝓕 D M a d ν A χ
  brownian : ∃ B, BrownianFamily P 𝓕 B ∧ ProblemDriver H P D a d ν A χ B
  pathwise : ∀ {𝓖 : Filtration ℝ m} {E : ℝ → W → ClassicalDual}
      {B : RealMode → ℝ → W → ℝ}, MartingaleProblem H P 𝓖 E M a d ν A χ →
    D 0 =ᵐ[P] E 0 → ProblemDriver H P D a d ν A χ B → ProblemDriver H P E a d ν A χ B →
    ∀ᵐ w ∂P, ∀ t, 0 ≤ t → D t w = E t w
  law : ∀ {W' : Type} [m' : MeasurableSpace W'] {R : Measure W'} [IsProbabilityMeasure R]
      {𝓖 : Filtration ℝ m'} {E : ℝ → W' → ClassicalDual},
    MartingaleProblem H R 𝓖 E M a d ν A χ → P.map (D 0) = R.map (E 0) →
    (∃ (Y : FieldVersions H W) (Z : FieldVersions H W'),
      (∀ᵐ w ∂P, ∀ t, 0 ≤ t → Y.asDual t w = D t w) ∧
      (∀ᵐ w ∂R, ∀ t, 0 ≤ t → Z.asDual t w = E t w) ∧
      ∀ s : ℝ, ∀ hs : 0 < s, ∀ T, 0 ≤ T → P.map (Y.path hs T) = R.map (Z.path hs T)) ∧
    ∀ {B : RealMode → ℝ → W → ℝ} {B' : RealMode → ℝ → W' → ℝ},
      ProblemDriver H P D a d ν A χ B → ProblemDriver H R E a d ν A χ B' →
      P.map (jointDual D B) = R.map (jointDual E B')

theorem MartingaleProblem.unique (h : MartingaleProblem H P 𝓕 D M a d ν A χ)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : 0 ≤ χ) :
    UniqueProblem H P 𝓕 D M a d ν A χ := by
  obtain ⟨_,_,hy⟩ := h.realize hc
  obtain ⟨B,hb,he⟩ := hy.brownian ha hd
  refine ⟨h,⟨B,hb,(hy.driver_iff hc).mpr he⟩,?_,?_⟩
  · intro 𝓖 E B g h0 hn hn'
    obtain ⟨_,_,hz⟩ := g.realize hc
    exact hy.pathwise hz hν hc h0 ((hy.driver_iff hc).mp hn) ((hz.driver_iff hc).mp hn')
  intro W' m' R hR 𝓖 E g h0
  obtain ⟨_,_,hz⟩ := g.realize hc
  exact ⟨hy.path_laws hz ha hd hν hc h0,fun hn hn' =>
    hy.joint_law hz ha hd hν hc h0 ((hy.driver_iff hc).mp hn) ((hz.driver_iff hc).mp hn')⟩

theorem MartingaleSolution.classical_unique (h : MartingaleSolution P 𝓕 Y M a d ν A χ G L)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : 0 ≤ χ) :
    UniqueProblem H P 𝓕 Y.asDual M a d ν A χ :=
  (h.problem hc).unique ha hd hν hc

end Kawasaki

