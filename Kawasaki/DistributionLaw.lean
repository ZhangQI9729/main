import Kawasaki.DistributionPathwise

/-! Uniqueness of the joint law of the full distribution process and its Brownian coordinates. -/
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

def jointDual (D : ℝ → W → ClassicalDual) (B : RealMode → ℝ → W → ℝ) (w : W) :=
  (fun t : ℝ≥0 => D t w,fun i (t : ℝ≥0) => B i t w)

def toDualPair (p : (ℝ≥0 → Spectrum) × (RealMode → ℝ≥0 → ℝ)) :=
  (dualHistory p.1,p.2)

theorem toDualPair_meas : Measurable toDualPair :=
  (dualHistory_meas.comp measurable_fst).prodMk measurable_snd

namespace DistributionSolution
variable (h : DistributionSolution P 𝓕 D M a d ν A χ G L)
include h

theorem pair_law (ha : 0 < a) (hd : 0 < d)
    (he : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → Y.asDual t w = D t w)
    (hn : DistributionNoise P D L a d ν A χ B) :
    P.map (jointDual D B) =
      (P.map (fun w => (OU.spectra Y w,fun i (t : ℝ≥0) => B i t w))).map toDualPair := by
  obtain ⟨B',hb',hn'⟩ := h.brownian ha hd
  have heq : (fun w => (OU.spectra Y w,fun i (t : ℝ≥0) => B i t w)) =ᵐ[P]
      (fun w => (OU.spectra Y w,fun i (t : ℝ≥0) => B' i t w)) := by
    filter_upwards [hn,hn'] with w hw hw'
    refine Prod.ext rfl (funext fun i => funext fun t => ?_)
    exact mul_left_cancel₀ (OU.amplitude_pos ha hd i).ne'
      ((hw i t t.2).trans (hw' i t t.2).symm)
  have hm : Measurable (fun w i (t : ℝ≥0) => B' i t w) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun t =>
      ((hb'.scalar i).adapted t t.2).mono (𝓕.le t) le_rfl
  rw [Measure.map_congr heq,Measure.map_map toDualPair_meas ((OU.spectra_meas Y).prodMk hm)]
  apply Measure.map_congr
  filter_upwards [he,heq] with w hw hw'
  simp only [Function.comp_apply,toDualPair,Y.dualHistory_eq,jointDual]
  have hs := congrArg Prod.snd hw'
  exact Prod.ext (funext fun t => (hw t t.2).symm) hs

theorem joint_law (g : DistributionSolution R 𝓖 D' M a d ν A χ G' L')
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : 0 ≤ χ)
    (h0 : P.map (D 0) = R.map (D' 0))
    (hn : DistributionNoise P D L a d ν A χ B)
    (hn' : DistributionNoise R D' L' a d ν A χ B') :
    P.map (jointDual D B) = R.map (jointDual D' B') := by
  obtain ⟨Y,he,hy⟩ := h.lift hc
  obtain ⟨Z,hf,hz⟩ := g.lift hc
  have hi : P.map Y.initialDist = R.map Z.initialDist := by rw [h.initial he,g.initial hf,h0]
  rw [h.pair_law ha hd he hn,g.pair_law ha hd hf hn',
    ((hy.unique ha hd hν).law hz hi).2 (hn.coordinates he hy) (hn'.coordinates hf hz)]

end DistributionSolution

end Kawasaki

