import Kawasaki.DualIdentities
import Kawasaki.LocalWeak

/-! Transfer the distributional equations on one time window to the Fourier martingale problem. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}

theorem DualIdentities.brackets (h : DualIdentities P 𝓕 D L a d ν A χ T) :
    ∃ N : Probe → ℝ → W → ℝ,
      (∀ p, ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, N p t w = p.distributionMP ν A χ D L t w) ∧
      ∀ p q, LinearBracket P 𝓕 T (N p) (N q) (p.energy q a d) := by
  obtain ⟨N,hn,hm,hb⟩ := h
  have hs (p) : SquareMartingale P 𝓕 T (N p) :=
    ⟨(hm p).1,(hm p).2.1,(hm p).2.2,fun _ ht => (hb p p).square ht⟩
  refine ⟨N,hn,fun p q => ?_⟩
  rw [Probe.energy_integral]
  exact ⟨hs p,hs q,hb p q⟩

theorem DualIdentities.transfer (h : DualIdentities P 𝓕 D L a d ν A χ T)
    (he : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, Y.asDual t w = D t w)
    (hr : ∀ᵐ w ∂P, ∀ t, RealSpectrum (coeff H (-1) (Y.state zero_lt_one t w)))
    (hg : χ ≠ 0 → WickOn P Y (wickScale a d ν) T 3 L) :
    MartingaleIdentities P (augmentedPast P 𝓕) (Y.state zero_lt_one)
      (fun t w => L (w,t)) a d ν A χ T := by
  obtain ⟨N,hn,hb⟩ := h.brackets
  refine ⟨N,fun p => ?_,fun p q => (hb p q).augment⟩
  filter_upwards [hn p,he,weak_eq_on (ν := ν) (A := A) hr hg] with w hw hx hy t ht
  exact (hw t ht).trans ((p.distribution_congr ht hx).trans (hy p t ht))

omit [IsProbabilityMeasure P] in
theorem FieldVersions.from_asDual (Y : FieldVersions H W) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (w : W) : classical (fromLittle H s (Y.field hs t w)) = Y.asDual t w := by
  rw [FieldVersions.asDual,Y.state_eq _ ht]
  simp only [Function.comp_apply]
  apply congrArg classical
  apply modes_inj
  rw [modes_little H hs.le,modes_little H zero_le_one]
  exact Y.consistent hs zero_lt_one w ht

omit [IsProbabilityMeasure P] in
theorem FieldVersions.augmented (Y : FieldVersions H W) {t : ℝ} (ht : 0 ≤ t)
    (he : Y.asDual t =ᵐ[P] D t) (hm : Measurable[𝓕 t] (D t)) :
    Measurable[augmentedPast P 𝓕 t] (Y.field zero_lt_one t) := by
  have ha : Measurable (Y.asDual t) :=
    classical.continuous.measurable.comp ((little_cont H zero_le_one).measurable.comp
      (Y.measurable zero_lt_one _))
  apply TorusDist.little_measurable (m := augmentedPast P 𝓕 t) zero_le_one
  rw [← Y.state_eq _ ht]
  exact augmentedPast.measurable ha hm he

omit [IsProbabilityMeasure P] in
theorem FieldVersions.mass_of_dual (Y : FieldVersions H W)
    (he : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → Y.asDual t w = D t w)
    (hm : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → (D t w).real ∧ (D t w).eval (basis 0) = M) :
    ∀ᵐ w ∂P, ∀ t, 0 ≤ t → ∀ s : ℝ, ∀ hs : 0 < s,
      coeff H (-s) (Y.field hs t w) 0 = (M:ℂ) ∧ RealSpectrum (coeff H (-s) (Y.field hs t w)) := by
  filter_upwards [he,hm] with w hw hz t ht s hs
  have h := hz t ht
  rw [← hw t ht,← Y.from_asDual hs ht w,real_iff,eval_one,modes_little H hs.le] at h
  exact h.symm

end Kawasaki

