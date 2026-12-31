import Kawasaki.SignalFactor
import Kawasaki.NoiseConverse

/-! §6 l:conservative-noise in both directions. The product extension
preserves the original probability law. Its entire future Gaussian
noise is independent of the original past, at each nonnegative time. -/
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

theorem SignalNoise.filtered {Z : Isonormal (P.prod Q) SpaceTime}
    (h : SignalNoise P Q N a d Z) (hN : ProbeMartingales P 𝓕 a d N) :
    FilteredNoise P 𝓕 Prod.fst Z :=
  FilteredNoise.of_wave measurePreserving_fst (fun _ _ hA _ hx => h.factor hN hA hx)

theorem FieldSolution.filtered_representation (h : FieldSolution P Y m₀ a d ν A χ U V)
    (ha : 0 < a) (hd : 0 < d) :
    ∃ (S : Set SpaceTime) (ξ : Isonormal (P.prod (NormalCoordinates.law S)) SpaceTime),
      FilteredNoise P Y.history Prod.fst ξ ∧ RepresentsMP Prod.fst ξ Y V a d ν A χ := by
  obtain ⟨N,hN,he⟩ := h.martingales
  obtain ⟨S,Z,hZ⟩ := hN.signal_noise ha hd
  refine ⟨S,Z,hZ.filtered hN,fun p t => ?_⟩
  have hz := hZ.signal (p,t)
  simp only [signalFamily,map_smul] at hz
  filter_upwards [hz,(measurePreserving_fst (ν := NormalCoordinates.law S)).quasiMeasurePreserving.ae
    (he p),Lp.coeFn_smul (sigmaStar a d) (Z.action (p.direction t))] with z h1 h2 h3
  exact (h2 t.val t.property).symm.trans (h1.symm.trans h3)

end Kawasaki
