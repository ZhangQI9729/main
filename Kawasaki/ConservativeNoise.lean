import Kawasaki.SpaceTime
import Kawasaki.TimeCovariance

/-! §6 l:conservative-noise, realization on an independent extension.
The white noise is a Gaussian linear isometry on the full real
L² space of vector fields. Each time-indexed integral has the given
continuous martingale as its version. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}
variable {a d ν A χ m₀ : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}

theorem Probe.scaled_inner (ha : 0 < a) (hd : 0 < d) (p q : Probe) (s t : ℝ≥0) :
    inner ℝ (sigmaStar a d • p.direction s) (sigmaStar a d • q.direction t) =
      min s.val t.val * p.energy q a d := by
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,sigmaStar_sq ha hd,
    Probe.direction_inner,Probe.energy]
  ring

theorem ProbeMartingales.white_noise (h : ProbeMartingales P 𝓕 a d N)
    (ha : 0 < a) (hd : 0 < d) :
    ∃ (s : Set SpaceTime) (ξ : Isonormal (P.prod (NormalCoordinates.law s)) SpaceTime),
      ∀ (p : Probe) (t : ℝ≥0), ∀ᵐ z ∂P.prod (NormalCoordinates.law s),
        N p t.val z.1 = sigmaStar a d * ξ.action (p.direction t) z := by
  let x (i : Probe × ℝ≥0) := sigmaStar a d • i.1.direction i.2
  have hh : DeterministicBrackets P 𝓕 (fun i : Probe × ℝ≥0 => N i.1)
      (fun i j => i.1.energy j.1 a d) := fun T hT i j => h.bracket T hT i.1 j.1
  obtain ⟨s,ξ,hξ⟩ := hh.extension x Prod.snd (fun i j =>
    Probe.scaled_inner ha hd i.1 j.1 i.2 j.2)
  refine ⟨s,ξ,fun p t => ?_⟩
  have he := hξ (p,t)
  simp only [x,map_smul] at he
  filter_upwards [he,Lp.coeFn_smul (sigmaStar a d) (ξ.action (p.direction t))] with z hz hs
  exact hz.symm.trans hs

theorem FieldSolution.conservative_noise (h : FieldSolution P Y m₀ a d ν A χ U V)
    (ha : 0 < a) (hd : 0 < d) :
    ∃ N, ProbeMartingales P Y.history a d N ∧
      (∀ p, ∀ᵐ w ∂P, ∀ t, 0 ≤ t → N p t w = fieldMP Y V ν A χ p t w) ∧
      BrownianFamily P Y.history (ProbeMartingales.fourierNoise N a d) ∧
      (∃ (s : Set SpaceTime) (ξ : Isonormal (P.prod (NormalCoordinates.law s)) SpaceTime),
        ∀ (p : Probe) (t : ℝ≥0), ∀ᵐ z ∂P.prod (NormalCoordinates.law s),
          fieldMP Y V ν A χ p t.val z.1 = sigmaStar a d * ξ.action (p.direction t) z) := by
  obtain ⟨N,hN,he,hB,_⟩ := h.brownian ha hd
  obtain ⟨s,ξ,hξ⟩ := hN.white_noise ha hd
  refine ⟨N,hN,he,hB,s,ξ,fun p t => ?_⟩
  filter_upwards [hξ p t,(measurePreserving_fst (ν := NormalCoordinates.law s)).quasiMeasurePreserving.ae
    (he p)] with z hz hz'
  exact (hz' t.val t.property).symm.trans hz

end Kawasaki
