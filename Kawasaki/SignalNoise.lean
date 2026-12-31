import Kawasaki.FutureIndependence
import Kawasaki.FutureSums

/-! The product construction keeps the orthogonal complement on the
second probability space. This detail is used for filtered independence. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}
variable {a d ν A χ m₀ : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}
variable {D : Type} [mD : MeasurableSpace D] {Q : Measure D} [IsProbabilityMeasure Q]
    {π : D → W} {ξ : Isonormal Q SpaceTime} {s t T : ℝ}
open Submodule

structure SignalNoise (P : Measure W) (Q : Measure D) (N : Probe → ℝ → W → ℝ)
    (a d : ℝ) (Z : Isonormal (P.prod Q) SpaceTime) : Prop where
  signal : ∀ i : Probe × ℝ≥0, ∀ᵐ z ∂P.prod Q, Z.action (signalFamily a d i) z = N i.1 i.2.val z.1
  perp : ∀ x ∈ (Isonormal.generated (signalFamily a d))ᗮ, ∃ G : D → ℝ,
    ∀ᵐ z ∂P.prod Q, Z.action x z = G z.2

theorem ProbeMartingales.signal_noise (h : ProbeMartingales P 𝓕 a d N) (ha : 0 < a) (hd : 0 < d) :
    ∃ (S : Set SpaceTime) (Z : Isonormal (P.prod (NormalCoordinates.law S)) SpaceTime),
      SignalNoise P (NormalCoordinates.law S) N a d Z := by
  let x := signalFamily a d
  let V := Isonormal.generated x
  haveI : CompleteSpace V := (span ℝ (range x)).isClosed_topologicalClosure.completeSpace_coe
  have hh : DeterministicBrackets P 𝓕 (fun i : Probe × ℝ≥0 => N i.1)
      (fun i j => i.1.energy j.1 a d) := fun T hT i j => h.bracket T hT i.1 j.1
  let Y := hh.variableAt Prod.snd
  have he (i j : Probe × ℝ≥0) :
      inner ℝ (Isonormal.generator x i) (Isonormal.generator x j) = inner ℝ (Y i) (Y j) := by
    change inner ℝ (sigmaStar a d • i.1.direction i.2) (sigmaStar a d • j.1.direction j.2) = _
    rw [Probe.scaled_inner ha hd,← hh.mixed i j i.2 j.2,random_inner]
    apply integral_congr_ae
    filter_upwards [hh.variableAt_eq Prod.snd i,hh.variableAt_eq Prod.snd j] with w h1 h2
    exact congrArg₂ (· * ·) h1.symm h2.symm
  have hg (S : Finset (Probe × ℝ≥0)) (c : Probe × ℝ≥0 → ℝ) : NormalWave (∑ i ∈ S, c i • Y i) :=
    (hh.normal S c Prod.snd).lift (lp_sum_rep _ _ (hh.variableAt_eq Prod.snd) S c)
  obtain ⟨X,hX⟩ := Isonormal.of_gram he (Isonormal.generated_dense x) hg
  obtain ⟨S,⟨G⟩⟩ := NormalCoordinates.exists_isonormal SpaceTime
  let R := NormalCoordinates.law S
  refine ⟨S,X.extend G,⟨fun i => ?_,fun u hu => ?_⟩⟩
  · change ∀ᵐ z ∂P.prod R, (X.extend G).action (Isonormal.generator x i).val z = _
    rw [X.extend_eq,hX]
    filter_upwards [Isonormal.leftLift_eq (Q := R) (Y i),
      (measurePreserving_fst (ν := R)).quasiMeasurePreserving.ae (hh.variableAt_eq Prod.snd i)]
      with z hz hz'
    exact hz.trans hz'
  · refine ⟨G.action u,?_⟩
    change ∀ᵐ z ∂P.prod R, Isonormal.joined X G u z = _
    have hp : V.orthogonalProjection u = 0 := orthogonalProjection_eq_zero_iff.mpr hu
    have hp' : V.starProjection u = 0 := (starProjection_apply_eq_zero_iff V).mpr hu
    rw [Isonormal.joined_eq,hp,hp',sub_zero,map_zero,map_zero,zero_add]
    exact Isonormal.rightLift_eq (P := P) (G.action u)

end Kawasaki
