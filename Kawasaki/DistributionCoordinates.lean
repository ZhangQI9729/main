import Kawasaki.DistributionNoise

/-! Identification of the initial state and noise coordinates under a simultaneous modification. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}

def dualHistory (u : ℝ≥0 → Spectrum) : ℝ≥0 → ClassicalDual :=
  fun t => classical (fromModes (u t))

theorem dualHistory_meas : Measurable dualHistory :=
  measurable_pi_lambda _ fun _ => classical.continuous.measurable.comp
    (from_meas.comp (measurable_pi_apply _))

theorem FieldVersions.dualHistory_eq (Y : FieldVersions H W) (w : W) :
    dualHistory (OU.spectra Y w) = fun t : ℝ≥0 => Y.asDual t w := by
  funext t
  simp only [FieldVersions.asDual,Function.comp_apply,Y.state_eq _ (NNReal.coe_nonneg t)]
  rfl

theorem FieldVersions.dual_zero (Y : FieldVersions H W) (w : W) :
    classical.symm (Y.asDual 0 w) = Y.initialDist w := by
  simp only [FieldVersions.asDual,Y.state_eq _ le_rfl,Function.comp_apply,
    Homeomorph.symm_apply_apply]
  rfl

theorem DistributionNoise.coordinates {B : RealMode → ℝ → W → ℝ}
    (hb : DistributionNoise P D L a d ν A χ B)
    (he : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → Y.asDual t w = D t w)
    (h : MartingaleSolution P 𝓕 Y M a d ν A χ G L) :
    HasCoordinates P Y L a d ν A χ B := by
  filter_upwards [he,hb,ae_all_iff.mpr (fun n : ℕ => h.weak_eq (Nat.cast_nonneg n))]
    with w hw hn hw' i t ht
  have ht' : t ∈ Icc 0 (⌈t⌉₊:ℝ) := ⟨ht,Nat.le_ceil t⟩
  exact (hn i t ht).trans (((probe i).distribution_congr ht' (fun u hu => hw u hu.1)).trans
    (hw' _ (probe i) t ht'))

end Kawasaki

