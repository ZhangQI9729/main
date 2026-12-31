import Kawasaki.GlobalProblem

/-! Reading the Brownian coordinates requires only the L⁸ class on each interval. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}
local instance : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩


def ProblemDriver (H : Cutoff ρ) (P : Measure W) (D : ℝ → W → ClassicalDual)
    (a d ν A χ : ℝ) (B : RealMode → ℝ → W → ℝ) :=
  ∀ T, 0 ≤ T → ∃ V : WickClass H W T,
    (0 < χ → LimitsInTime P D (wickScale a d ν) T 3 V) ∧
    ∀ᵐ w ∂P, ∀ i t, t ∈ Icc 0 T → OU.amplitude a d i * B i t w =
      (probe i).distributionMP ν A χ D (WickClass.values V) t w

omit [IsProbabilityMeasure P] in
theorem LimitsInTime.mp {V : WickClass H W T}
    (h : 0 < χ → LimitsInTime P D (wickScale a d ν) T 3 V)
    (hg : 0 < χ → DualWick H P D (wickScale a d ν) 3 L)
    (ht : 0 ≤ T) (hc : 0 ≤ χ) :
    ∀ᵐ w ∂P, ∀ p : Probe, ∀ t ∈ Icc 0 T, p.distributionMP ν A χ D (WickClass.values V) t w =
      p.distributionMP ν A χ D L t w := by
  rcases hc.eq_or_lt with h0 | hp
  · simp only [← h0,Probe.distributionMP,Probe.weakDrift,zero_mul]
    exact ae_of_all _ fun _ _ _ _ => trivial
  have hi := (hg hp).2 T ht
  filter_upwards [tendstoInMeasure_ae_unique (h hp) hi.2,hi.1] with w hw hi' p t hu
  have hz : (V w : ℝ → Rough H) =ᵐ[timeLaw T] (fun t => L (w,t)) := by
    rw [hw,asTimeLp_eq hi']
    exact hi'.coeFn_toLp
  rw [Probe.distributionMP,Probe.distributionMP]
  congr 1
  rw [intervalIntegral.integral_of_le hu.1,intervalIntegral.integral_of_le hu.1]
  apply integral_congr_ae
  filter_upwards [hz.filter_mono (ae_mono (Measure.restrict_mono
    (Ioc_subset_Ioc_right hu.2) le_rfl))] with u hu'
  simp only [WickClass.values,hu']

omit [IsProbabilityMeasure P] in
theorem DistributionSolution.driver_iff {B : RealMode → ℝ → W → ℝ}
    (h : DistributionSolution P 𝓕 D M a d ν A χ G L) (hc : 0 ≤ χ) :
    ProblemDriver H P D a d ν A χ B ↔ DistributionNoise P D L a d ν A χ B := by
  have hg (hp : 0 < χ) := (h.wick hp).2
  constructor
  · intro hb
    have hh (n : ℕ) : ∀ᵐ w ∂P, ∀ i t, t ∈ Icc 0 (n:ℝ) → OU.amplitude a d i * B i t w =
        (probe i).distributionMP ν A χ D L t w := by
      obtain ⟨_,hv,he⟩ := hb n (Nat.cast_nonneg n)
      filter_upwards [he,LimitsInTime.mp hv hg (Nat.cast_nonneg n) hc] with w hw hv i t hu
      exact (hw i t hu).trans (hv _ t hu)
    filter_upwards [ae_all_iff.mpr hh] with w hw i t hu
    exact hw ⌈t⌉₊ i t ⟨hu,Nat.le_ceil t⟩
  intro hb T ht
  have hv : 0 < χ → LimitsInTime P D (wickScale a d ν) T 3 (asTimeLp (timeLaw T) 8 L) :=
    fun hp => ((hg hp).2 T ht).2
  refine ⟨_,hv,?_⟩
  filter_upwards [hb,LimitsInTime.mp hv hg ht hc] with w hw hv i t hu
  exact (hw i t hu.1).trans (hv _ t hu).symm

end Kawasaki

