import Kawasaki.DualDriftAdaptation

/-! Converse to l:conservative-noise on an arbitrary filtered extension. -/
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

theorem DistributionSolution.of_white_noise (h : FilteredNoise P 𝓕 π ξ)
    (hξ : RepresentsDual π ξ D L a d ν A χ)
    (ha : 0 < a) (hd : 0 < d) (hc : 0 ≤ χ)
    (had : ∀ t, 0 ≤ t → Measurable[𝓕 t] (D t)) (hr : AERegular H P D)
    (hm : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → (D t w).real ∧ (D t w).eval (basis 0) = M)
    (hw : 0 < χ → DualWick H P D (wickScale a d ν) 2 G ∧ DualWick H P D (wickScale a d ν) 3 L) :
    DistributionSolution P 𝓕 D M a d ν A χ G L := by
  refine ⟨had,hr,hm,hw,fun T ht => ?_⟩
  choose N hN using dual_adapted_version (ν := ν) (A := A) (χ := χ) had hr hm
    (fun hi => (hw (hc.lt_of_ne hi.symm)).2) ht
  have hn (p : Probe) : ReceivedNoise P 𝓕 π ξ a d T p (N p) := by
    refine ⟨h,(hN p).zero,(hN p).adapted,(hN p).cont,fun t hu => ?_⟩
    let r : ℝ≥0 := ⟨t,hu.1⟩
    have he : t.toNNReal = r := Subtype.ext (Real.coe_toNNReal t hu.1)
    rw [Probe.signal,he,map_smul]
    filter_upwards [h.projection.quasiMeasurePreserving.ae (hN p).equal,hξ p r,
      Lp.coeFn_smul (sigmaStar a d) (ξ.action (p.direction r))] with z hz hw' he'
    exact (hz _ hu).trans (hw'.trans he'.symm)
  refine ⟨N,fun p => (hN p).equal,fun p => ⟨(hN p).zero,(hN p).cont,((hn p).mart ht).mart⟩,
    fun p q => ?_⟩
  unfold Probe.bracketCoeff
  rw [← Probe.energy_integral]
  exact ((hn p).bracket (hn q) ha hd ht).product

end Kawasaki

