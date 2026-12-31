import Kawasaki.DriftAdaptation

/-! An adapted version of the distributional martingale functional, before imposing any martingale identity. -/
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

theorem dual_adapted_version {c : ℝ}
    (ha : ∀ t, 0 ≤ t → Measurable[𝓕 t] (D t)) (hr : AERegular H P D)
    (hm : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → (D t w).real ∧ (D t w).eval (basis 0) = M)
    (hg : χ ≠ 0 → DualWick H P D c 3 L) (ht : 0 ≤ T) (p : Probe) :
    ∃ N, AdaptedVersion P 𝓕 T (p.distributionMP ν A χ D L) N := by
  obtain ⟨Y,hy⟩ := hr.versions fun t ht => (ha t ht).mono (𝓕.le t) le_rfl
  have hY : ∀ t, 0 ≤ t → Measurable[augmentedPast P 𝓕 t] (Y.field zero_lt_one t) :=
    fun t ht => Y.augmented ht (hy.mono fun _ hw => hw t ht) (ha t ht)
  have hsub := FieldVersions.history_sub hY
  have hG (hχ : χ ≠ 0) : WickOn P Y c T 3 L :=
    ⟨(hg hχ).1,((dualWick_iff hy _ _).mp (hg hχ)).2 _ ht⟩
  have hd : RemoveDrift P (Y.state zero_lt_one) (fun t w => L (w,t)) c ν A χ T := by
    by_cases hχ : χ = 0
    · rw [hχ]
      exact remove_linear _ _ _ _ _ _
    exact WickOn.removeDrift (hG hχ) _ _ _
  obtain ⟨B,hB⟩ := hd.adaptedVersion ht p
  obtain ⟨N,hN⟩ := augmentedPast.continuous_original hB.zero
    (fun t hu => (hB.adapted t hu).mono (hsub _ hu.1) le_rfl) hB.cont
  have hs := (Y.mass_of_dual hy hm).mono fun _ hu t => (hu _ (le_max_left 0 t) _ zero_lt_one).2
  refine ⟨N,hN.zero,hN.adapted,hN.cont,?_⟩
  filter_upwards [hN.equal,hB.equal,hy,weak_eq_on (ν := ν) (A := A) hs hG]
    with w hn hb hu hw t ht
  exact (hn t ht).trans ((hb t ht).trans
    ((p.distribution_congr ht (fun r hr => hu r hr.1)).trans (hw p t ht)).symm)

end Kawasaki

