import Kawasaki.RealWindowProblem

/-! On [0,T] the L⁸ Wick limit determines the driving coordinates. No continuation past T is requested. -/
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

local instance : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩


def WindowDriver (H : Cutoff ρ) (P : Measure W) (D : ℝ → W → ClassicalDual)
    (a d ν A χ T : ℝ) (B : RealMode → ℝ → W → ℝ) :=
  ∃ V : WickClass H W T, (0 < χ → RealLimitsInTime P D (wickScale a d ν) T 3 false V) ∧
    ∀ᵐ w ∂P, ∀ i t, t ∈ Icc 0 T → OU.amplitude a d i * B i t w =
      (probe i).distributionMP ν A χ D (WickClass.values V) t w

theorem WindowProblem.drivers (h : WindowProblem H P 𝓕 D M a d ν A χ T)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (ht : 0 ≤ T) :
    ∃ B, WindowDriver H P D a d ν A χ T B ∧ DiagonalBracket P 𝓕 T B (fun _ => 1) ∧
      ∀ {J : Type} [Fintype J] {f : J → RealMode}, Function.Injective f →
        ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ConditionalLaw P (𝓕 s)
          (jointInc (B ∘ f) s t) (normalProduct fun _ => t-s) := by
  obtain ⟨_,_,_,_,V,hw,hi⟩ := (window_problem_real ha hd hν ht).mp h
  obtain ⟨N,hN,hb⟩ := hi.brackets
  have hB := white_bracket (DiagonalBracket.of_brackets hb) ha hd
  refine ⟨_,⟨V,fun hp => (hw hp).2,?_⟩,hB,?_⟩
  · filter_upwards [ae_all_iff.mpr fun i => hN (probe i)] with w hw i t hu
    exact (mul_inv_cancel_left₀ (OU.amplitude_pos ha hd i).ne' _).trans (hw i t hu)
  intro J _ f hf s t hs hst ht'
  simpa only [mul_one] using hB.finite hs hst ht' hf

omit [IsProbabilityMeasure P] in
theorem WindowDriver.agree (hb : WindowDriver H P D a d ν A χ T B)
    (h : DistributionWindow P 𝓕 D M a d ν A χ T G L) (hc : 0 ≤ χ) :
    ∀ᵐ w ∂P, ∀ i t, t ∈ Icc 0 T → OU.amplitude a d i * B i t w =
      (probe i).distributionMP ν A χ D L t w := by
  obtain ⟨V,hV,he⟩ := hb
  rcases hc.eq_or_lt with h0 | hp
  · simpa only [← h0,Probe.distributionMP,Probe.weakDrift,zero_mul] using he
  have hu := (h.wick hp).2
  filter_upwards [he,tendstoInMeasure_ae_unique (hV hp).natural hu.2.2,hu.2.1] with w hw hw' hi i t ht
  have hz : (V w : ℝ → Rough H) =ᵐ[timeLaw T] (fun t => L (w,t)) := by
    rw [hw',asTimeLp_eq hi]
    exact hi.coeFn_toLp
  rw [hw i t ht,Probe.distributionMP,Probe.distributionMP]
  congr 1
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  filter_upwards [hz.filter_mono (ae_mono (Measure.restrict_mono
    (Ioc_subset_Ioc_right ht.2) le_rfl))] with u hu'
  simp only [WickClass.values,hu']

end Kawasaki

