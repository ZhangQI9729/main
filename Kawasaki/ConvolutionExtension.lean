import Kawasaki.ConvolutionInside

/-! Prescribed finite-window Brownian coordinates on the first factor, independent past on the second factor. -/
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

variable {η : Isonormal Q (insideSpace a d T)}

theorem inside_action (η : Isonormal Q (insideSpace a d T))
    (ξ : Isonormal P SpaceTime) (j : RealMode × Window T) :
    raw (η.extend ξ) a d j.1 j.2 =ᵐ[Q.prod P]
      (fun z => η.action (generator (insideAxis a d T) j) z.1) := by
  change (fun z => (η.extend ξ).action (generator (insideAxis a d T) j).val z) =ᵐ[Q.prod P] _
  rw [η.extend_eq]
  exact leftLift_eq _

theorem before_action (η : Isonormal Q (insideSpace a d T))
    (ξ : Isonormal P SpaceTime) (ha : 0 < a) (hd : 0 < d) (i : RealMode) (ht : t ≤ 0) :
    raw (η.extend ξ) a d i t =ᵐ[Q.prod P] (fun z => raw ξ a d i t z.2) := by
  let V := insideSpace a d T
  have he := before_perp ha hd ht i T
  have hp : V.orthogonalProjection (axis a d i t) = 0 :=
    orthogonalProjection_eq_zero_iff.mpr he
  have hp' : V.starProjection (axis a d i t) = 0 :=
    (starProjection_apply_eq_zero_iff V).mpr he
  change (fun z => joined η ξ (axis a d i t) z) =ᵐ[Q.prod P] _
  rw [joined_eq,hp,hp',map_zero,map_zero,zero_add,sub_zero]
  exact rightLift_eq _

theorem extend_coordinates (ha : 0 < a) (hd : 0 < d) (ht : 0 ≤ T)
    (hg : DiagonalBracket Q 𝓕 T G (fun _ => 1))
    (ξ : Isonormal P SpaceTime) :
    ∃ (B : RealMode → ℝ → W × Ω → ℝ) (R : RealMode → ℝ → Ω → ℝ),
      TwoSided (Q.prod P) B ∧ TwoSided P R ∧
      (∀ i t, t ∈ Icc 0 T → B i t =ᵐ[Q.prod P] (fun z => G i t z.1)) ∧
      ∀ i t, t ≤ 0 → B i t =ᵐ[Q.prod P] (fun z => R i t z.2) := by
  obtain ⟨η,hη⟩ := inside_representation ha hd ht hg
  obtain ⟨B,hB,hb⟩ := cylindrical (η.extend ξ) ha hd
  obtain ⟨R,hR,hr⟩ := cylindrical ξ ha hd
  refine ⟨B,R,hB,hR,fun i t h => ?_,fun i t h => ?_⟩
  · refine ((hb i t).trans (inside_action η ξ (i,⟨t,h⟩))).trans ?_
    exact (measurePreserving_fst (ν := P)).quasiMeasurePreserving.ae
      (hη (i,⟨t,h⟩)).symm
  · exact ((hb i t).trans (before_action η ξ ha hd i h)).trans
      ((measurePreserving_snd (μ := Q)).quasiMeasurePreserving.ae (hr i t).symm)

end Kawasaki.Convolution

