import Kawasaki.TimeClass

/-! The independently specified L⁸ limits on all finite intervals admit one common representative. -/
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


theorem LimitsInTime.all_windows {c : ℝ} {q : ℕ} {Z : ∀ T, 0 ≤ T → WickClass H W T}
    (h : ∀ T, ∀ ht : 0 ≤ T, LimitsInTime P D c T q (Z T ht))
    (he : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → Y.asDual t w = D t w) :
    ∃ G : W × ℝ → Rough H, DualWick H P D c q G ∧
      ∀ T, ∀ ht : 0 ≤ T, TimeRepresentative P (Z T ht) G := by
  let f n := wickField H (-1) (-(1/8)) c q n ∘ Y.base
  have hm (n) : Measurable (f n) :=
    (wickField_cont _ _ _ _ _ _).measurable.comp (Y.joint zero_lt_one)
  have hi (T : ℝ) (n) (w) : MemLp (fun t => f n (w,t)) 8 (timeLaw T) :=
    time_cont_lp ((wickField_cont _ _ _ _ _ _).comp (Y.state_cont zero_lt_one w)).continuousOn _
  have hl (T : ℝ) (ht : 0 ≤ T) := (h T ht).transfer
    (Y := Y) (he.mono fun _ hw t hu => hw t hu.1)
  obtain ⟨G,hg,u,hu,he'⟩ := borel_versions (fun i : ℕ => P.prod (timeLaw i)) f hm
    (fun i => cauchy_slices hm (hi i) (hl i (Nat.cast_nonneg i)))
  have hr (T : ℝ) (ht : 0 ≤ T) : TimeRepresentative P (Z T ht) G := by
    obtain ⟨i,hi'⟩ := exists_nat_ge T
    apply match_slices hu (hi T) (hl T ht)
    filter_upwards [Measure.ae_ae_of_ae_prod (he' i).1] with w hw
    exact hw.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hi') le_rfl))
  exact ⟨G,⟨hg,fun T ht => ((h T ht).version hg (hr T ht)).2⟩,hr⟩

omit [IsProbabilityMeasure P] in
theorem DualIdentities.change_version {V : W × ℝ → Rough H}
    (h : DualIdentities P 𝓕 D L a d ν A χ T)
    (he : 0 < χ → ∀ᵐ w ∂P, ∀ᵐ t ∂timeLaw T, L (w,t) = V (w,t)) (hc : 0 ≤ χ) :
    DualIdentities P 𝓕 D V a d ν A χ T := by
  obtain ⟨N,hn,hm,hb⟩ := h
  refine ⟨N,fun p => ?_,hm,hb⟩
  rcases hc.eq_or_lt with h0 | hp
  · simpa only [← h0,Probe.distributionMP,Probe.weakDrift,zero_mul] using hn p
  filter_upwards [hn p,he hp] with w hw hw' t ht
  rw [hw t ht,Probe.distributionMP,Probe.distributionMP]
  congr 1
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  filter_upwards [hw'.filter_mono (ae_mono (Measure.restrict_mono
    (Ioc_subset_Ioc_right ht.2) le_rfl))] with u hu
  rw [hu]

end Kawasaki

