import Kawasaki.ConvolutionPullback
import Kawasaki.FutureDirections

/-! Realize all input increments on their generated Hilbert subspace. Earlier directions are orthogonal to the entire subspace. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode JumpSystem
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν} {B : RealMode → ℝ → Ω → ℝ}
  {ρ : Plane → ℝ} {H : Cutoff ρ} {X : Ω → ℝ → RealMode → ℝ}
  {Z : Ω → C(Window T,Spectrum)}

open Submodule Isonormal
variable {W : Type} [m : MeasurableSpace W] {Q : Measure W} [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ m} {G : RealMode → ℝ → W → ℝ} {ι : Type}
  {μ : Measure (ι → ℝ)} {Y : W → ι → ℝ} {L : Ω → ι → ℝ} {z : ι → SpaceTime}

def insideAxis (a d T : ℝ) (j : RealMode × Window T) := axis a d j.1 j.2.val

def insideSpace (a d T : ℝ) := generated (insideAxis a d T)

instance (a d T : ℝ) : CompleteSpace (insideSpace a d T) :=
  (span ℝ (range (insideAxis a d T))).isClosed_topologicalClosure.completeSpace_coe

theorem before_perp (ha : 0 < a) (hd : 0 < d) (ht : t ≤ 0) (i : RealMode) (T : ℝ) :
    axis a d i t ∈ (insideSpace a d T)ᗮ := by
  have h0 (j) : axis a d j 0 = 0 := by
    rw [axis,← norm_eq_zero,← sq_eq_zero_iff,channel_norm ha hd]
    simp [signed]
  apply generated_perp
  intro j
  have hx := axis_diff a d j.1 j.2.property.1
  have hy := axis_diff a d i ht
  rw [h0,sub_zero] at hx
  rw [h0,zero_sub] at hy
  rw [insideAxis,hx,← neg_neg (axis a d i t),hy,inner_neg_right,
    disjoint a d ha hd (Or.inr (Set.disjoint_left.mpr fun _ hx hy =>
      (not_lt.mpr hy.2) hx.1)),neg_zero]

theorem inside_representation (ha : 0 < a) (hd : 0 < d) (ht : 0 ≤ T)
    (hg : DiagonalBracket Q 𝓕 T G (fun _ => 1)) :
    ∃ η : Isonormal Q (insideSpace a d T), ∀ j : RealMode × Window T,
      G j.1 j.2 =ᵐ[Q] η.action (generator (insideAxis a d T) j) := by
  obtain ⟨S,⟨ξ⟩⟩ := NormalCoordinates.exists_isonormal SpaceTime
  obtain ⟨B,hb,h⟩ := cylindrical ξ ha hd
  exact copy_array (z := insideAxis a d T) ξ (hb.array_meas T) (bracket_array_meas hg)
    (hb.array_law ht hg).symm (fun i => h i.1 i.2)

end Kawasaki.Convolution

