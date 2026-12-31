import Kawasaki.DistributionNoise
import Kawasaki.FilteredRepresentation

/-! l:conservative-noise for any given filtration, on the original weak-dual process. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}
    {E : Type} [mE : MeasurableSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
    {π : E → W} {ξ : Isonormal Q SpaceTime}
open ProbabilityTheory

def RepresentsDual (π : E → W) (ξ : Isonormal Q SpaceTime) (D : ℝ → W → ClassicalDual)
    (L : W × ℝ → Rough H) (a d ν A χ : ℝ) : Prop :=
  ∀ (p : Probe) (t : ℝ≥0), ∀ᵐ z ∂Q, p.distributionMP ν A χ D L t.val (π z) =
    sigmaStar a d * ξ.action (p.direction t) z

theorem DistributionSolution.conservative_noise (h : DistributionSolution P 𝓕 D M a d ν A χ G L)
    (ha : 0 < a) (hd : 0 < d) :
    (∃ B, BrownianFamily P 𝓕 B ∧ DistributionNoise P D L a d ν A χ B ∧
      IndepFun (D 0) (fun w i (t : ℝ≥0) => B i t.val w) P) ∧
    (∃ (S : Set SpaceTime) (Z : Isonormal (P.prod (NormalCoordinates.law S)) SpaceTime),
      FilteredNoise P 𝓕 Prod.fst Z ∧ RepresentsDual Prod.fst Z D L a d ν A χ) := by
  obtain ⟨B,hB,hb⟩ := h.brownian ha hd
  obtain ⟨N,hN,he⟩ := h.martingales
  obtain ⟨S,Z,hZ⟩ := hN.signal_noise ha hd
  refine ⟨⟨B,hB,hb,hB.initial (h.adapted _ le_rfl)⟩,S,Z,hZ.filtered hN,fun p t => ?_⟩
  have hz := hZ.signal (p,t)
  simp only [signalFamily,map_smul] at hz
  filter_upwards [hz,(measurePreserving_fst (ν := NormalCoordinates.law S)).quasiMeasurePreserving.ae
    (he p),Lp.coeFn_smul (sigmaStar a d) (Z.action (p.direction t))] with z h1 h2 h3
  exact (h2 t.val t.property).symm.trans (h1.symm.trans h3)

end Kawasaki

