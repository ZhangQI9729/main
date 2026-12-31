import Kawasaki.DistributionTransfer
import Kawasaki.WeakEquation

/-! Global martingale solutions directly on the weak dual, with arbitrary filtration and no version data. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}

structure DistributionSolution (P : Measure W) (𝓕 : Filtration ℝ m) (D : ℝ → W → ClassicalDual)
    (M a d ν A χ : ℝ) (G L : W × ℝ → Rough H) : Prop where
  adapted : ∀ t, 0 ≤ t → Measurable[𝓕 t] (D t)
  regular : AERegular H P D
  mass : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → (D t w).real ∧ (D t w).eval (basis 0) = M
  wick : 0 < χ → DualWick H P D (wickScale a d ν) 2 G ∧ DualWick H P D (wickScale a d ν) 3 L
  identities : ∀ T, 0 ≤ T → DualIdentities P 𝓕 D L a d ν A χ T

theorem DistributionSolution.lift (h : DistributionSolution P 𝓕 D M a d ν A χ G L)
    (hc : 0 ≤ χ) :
    ∃ Y : FieldVersions H W, (∀ᵐ w ∂P, ∀ t, 0 ≤ t → Y.asDual t w = D t w) ∧
      MartingaleSolution P (augmentedPast P 𝓕) Y M a d ν A χ G L := by
  obtain ⟨Y,he⟩ := h.regular.versions fun t ht => (h.adapted t ht).mono (𝓕.le t) le_rfl
  have hm := Y.mass_of_dual he h.mass
  have hw (hn : χ ≠ 0) := h.wick (hc.lt_of_ne hn.symm)
  refine ⟨Y,he,fun t ht => Y.augmented ht (he.mono fun _ hw => hw t ht) (h.adapted t ht),hm,
    fun hn => ⟨(dualWick_iff he _ _).mp (hw hn).1,(dualWick_iff he _ _).mp (hw hn).2⟩,?_⟩
  intro T ht
  exact (h.identities T ht).transfer (he.mono fun _ hu t h' => hu t h'.1)
    (hm.mono fun _ hu t => (hu _ (le_max_left 0 t) _ zero_lt_one).2)
    (fun hn => ⟨(hw hn).2.1,((dualWick_iff he _ _).mp (hw hn).2).2 T ht⟩)

theorem MartingaleSolution.distribution (h : MartingaleSolution P 𝓕 Y M a d ν A χ G L) :
    DistributionSolution P 𝓕 Y.asDual M a d ν A χ G L := by
  have he : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → Y.asDual t w = Y.asDual t w :=
    ae_of_all _ fun _ _ _ => rfl
  refine ⟨fun _ ht => h.dual_adapted ht,?_,h.dual_mass,fun hc =>
    ⟨(dualWick_iff he _ _).mpr (h.wick hc.ne').1,(dualWick_iff he _ _).mpr (h.wick hc.ne').2⟩,?_⟩
  · intro s hs T _
    refine ae_of_all _ fun w => ⟨⟨fun t => Y.state hs t w,
      (Y.state_cont hs w).comp continuous_subtype_val⟩,?_⟩
    intro t
    change classical (fromLittle H s (Y.state hs t w)) = _
    rw [Y.state_eq _ t.property.1]
    exact Y.from_asDual hs t.property.1 w
  intro T ht
  obtain ⟨N,hn,hb⟩ := h.weak_equation
  exact ⟨N,fun p => hn.mono fun _ hw t ht' => hw p t ht'.1,fun p =>
    ⟨(hb T ht p p).left.zero,(hb T ht p p).left.cont,(hb T ht p p).left.mart⟩,
    fun p q => (hb T ht p q).product⟩

end Kawasaki

