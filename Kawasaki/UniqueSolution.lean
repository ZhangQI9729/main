import Kawasaki.DirectUniqueness
import Kawasaki.DistributionProjection

/-! Uniqueness for Definition def:martingale, with unrestricted filtrations and auxiliary randomness. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}

def HasCoordinates (P : Measure W) (Y : FieldVersions H W) (L : W × ℝ → Rough H)
    (a d ν A χ : ℝ) (B : RealMode → ℝ → W → ℝ) : Prop :=
  ∀ᵐ w ∂P, ∀ i t, 0 ≤ t →
    OU.amplitude a d i * B i t w = processMP Y L ν A χ (probe i) t w

structure UniqueSolution (P : Measure W) (𝓕 : Filtration ℝ m) (Y : FieldVersions H W)
    (M a d ν A χ : ℝ) (G L : W × ℝ → Rough H) : Prop
    extends MartingaleSolution P 𝓕 Y M a d ν A χ G L where
  brownian : ∃ B, BrownianFamily P 𝓕 B ∧ HasCoordinates P Y L a d ν A χ B
  pathwise : ∀ {𝓖 : Filtration ℝ m} {Z : FieldVersions H W} {G' L' : W × ℝ → Rough H}
      {B : RealMode → ℝ → W → ℝ}, MartingaleSolution P 𝓖 Z M a d ν A χ G' L' →
    Y.initialDist =ᵐ[P] Z.initialDist →
    HasCoordinates P Y L a d ν A χ B → HasCoordinates P Z L' a d ν A χ B →
    ∀ᵐ w ∂P, ∀ t, 0 ≤ t → ∀ s : ℝ, ∀ hs : 0 < s, Y.field hs t w = Z.field hs t w
  law : ∀ {W' : Type} [m' : MeasurableSpace W'] {R : Measure W'} [IsProbabilityMeasure R]
      {𝓖 : Filtration ℝ m'} {Z : FieldVersions H W'} {G' L' : W' × ℝ → Rough H},
    MartingaleSolution R 𝓖 Z M a d ν A χ G' L' → P.map Y.initialDist = R.map Z.initialDist →
    (∀ s : ℝ, ∀ hs : 0 < s, ∀ T, 0 ≤ T → P.map (Y.path hs T) = R.map (Z.path hs T)) ∧
    ∀ {B : RealMode → ℝ → W → ℝ} {B' : RealMode → ℝ → W' → ℝ},
      HasCoordinates P Y L a d ν A χ B → HasCoordinates R Z L' a d ν A χ B' →
      P.map (fun w => (OU.spectra Y w,fun i (t : ℝ≥0) => B i t w)) =
        R.map (fun w => (OU.spectra Z w,fun i (t : ℝ≥0) => B' i t w))

theorem MartingaleSolution.unique (h : MartingaleSolution P 𝓕 Y M a d ν A χ G L)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) :
    UniqueSolution P 𝓕 Y M a d ν A χ G L where
  toMartingaleSolution := h
  brownian := h.brownian ha hd
  pathwise := by
    intro 𝓖 Z G' L' B g h0 hn hn'
    have he : Y.initial =ᵐ[P] Z.initial := by
      rw [← Y.modes_dist,← Z.modes_dist]
      exact h0.mono fun _ hw => congrArg TorusDist.modes hw
    exact h.pathwise g hν he (B := B) (fun i t ht => hn.mono fun _ hw => hw i t ht)
      (fun i t ht => hn'.mono fun _ hw => hw i t ht)
  law := by
    intro W' m' R hR 𝓖 Z G' L' g h0
    have he := congrArg (Measure.map TorusDist.modes) h0
    rw [Measure.map_map TorusDist.modes_cont.measurable Y.initialDist_meas,
      Measure.map_map TorusDist.modes_cont.measurable Z.initialDist_meas,
      Y.modes_dist,Z.modes_dist] at he
    exact ⟨fun _ hs _ ht => h.same_path g hν he hs ht,fun hn hn' =>
      h.joint_law g ha hd hν he hn hn'⟩

end Kawasaki

