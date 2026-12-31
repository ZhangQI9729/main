import Kawasaki.WindowWeakLimit

/-! Natural filtration of a raw process stopped at T and frozen at zero before time zero. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}
    {hD : ∀ t ∈ Icc 0 T, Measurable (D t)} {hT : 0 ≤ T}

def distributionPast (hT : 0 ≤ T) (hD : ∀ t ∈ Icc 0 T, Measurable (D t)) : Filtration ℝ m where
  seq t := ⨆ u ≤ t, MeasurableSpace.comap (D (clipTime T u)) inferInstance
  mono' _ _ h := iSup₂_le fun u hu => le_iSup₂_of_le u (hu.trans h) le_rfl
  le' _ := iSup₂_le fun u _ => measurable_iff_comap_le.mp (hD _ (clipTime_mem hT u))

omit [IsProbabilityMeasure P] in
theorem distributionPast.adapted (t : ℝ) :
    Measurable[distributionPast hT hD t] (D (clipTime T t)) :=
  measurable_iff_comap_le.mpr (le_iSup₂_of_le t le_rfl le_rfl)

omit [IsProbabilityMeasure P] in
theorem complete_mono {𝓕 𝓖 : Filtration ℝ m} (h : 𝓕 ≤ augmentedPast P 𝓖) :
    completedPast P 𝓕 ≤ completedPast P 𝓖 := by
  rintro t A ⟨B,hB,he⟩
  obtain ⟨_,C,hC,he'⟩ := h t B hB
  exact ⟨C,hC,he.trans he'⟩

omit [IsProbabilityMeasure P] in
theorem distributionPast.completed
    (he : ∀ᵐ w ∂P, ∀ t, 0 ≤ t → Y.asDual t w = D (clipTime T t) w) :
    completedPast P Y.history = completedPast P (distributionPast hT hD) := by
  have hu (r) : Y.asDual r =ᵐ[P] D (clipTime T r) := by
    filter_upwards [he] with w hw
    have he' := hw (max 0 r) (le_max_left _ _)
    simpa only [FieldVersions.asDual,FieldVersions.state,Function.comp_apply,
      clipTime,max_eq_right (le_max_left 0 r)] using he'
  have hm (r) : Measurable[Y.history r] (Y.asDual r) :=
    classical.continuous.measurable.comp ((little_cont H zero_le_one).measurable.comp
      (Y.adapted zero_lt_one r).measurable)
  apply le_antisymm <;> apply complete_mono <;> intro t <;> apply iSup₂_le <;> intro r hr
  · apply measurable_iff_comap_le.mp
    apply TorusDist.little_measurable (m := augmentedPast P (distributionPast hT hD) t) zero_le_one
    exact augmentedPast.measurable ((hm r).mono (Y.history.le r) le_rfl)
      ((distributionPast.adapted (hT := hT) (hD := hD) r).mono ((distributionPast hT hD).mono hr) le_rfl)
      (hu r)
  · exact measurable_iff_comap_le.mp (augmentedPast.measurable (hD _ (clipTime_mem hT r))
      ((hm r).mono (Y.history.mono hr) le_rfl) (hu r).symm)

end Kawasaki

