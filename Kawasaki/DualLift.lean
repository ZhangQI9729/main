import Kawasaki.AugmentedPast

/-! Recover consistent measurable paths from almost surely regular distribution-valued paths. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}

def AERegular (H : Cutoff ρ) (P : Measure W) (D : ℝ → W → ClassicalDual) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ T, 0 ≤ T → ∀ᵐ w ∂P, ∃ f : C(Window T,Little H (-s)),
    ∀ t, classical (fromLittle H s (f t)) = D t w

omit [IsProbabilityMeasure P] in
theorem TorusDist.little_measurable {s : ℝ} (hs : 0 ≤ s) {X : W → Little H (-s)}
    (hm : Measurable (classical ∘ fromLittle H s ∘ X)) : Measurable X := by
  apply (coeff_embedding H _).measurable_comp_iff.mp
  have h := modes_cont.measurable.comp (classical.symm.continuous.measurable.comp hm)
  simpa only [Function.comp_def,Homeomorph.symm_apply_apply,modes_little H hs] using h

theorem AERegular.versions (hr : AERegular H P D) (hm : ∀ t, 0 ≤ t → Measurable (D t)) :
    ∃ Y : FieldVersions H W, ∀ᵐ w ∂P, ∀ t, 0 ≤ t → Y.asDual t w = D t w := by
  obtain ⟨f,hf,he,hf'⟩ := rectify (ae_all_iff.mpr fun i => hr _ (loss_pos i) _ (horizon_pos i).le)
  choose g hg using hf'
  have hg' (i) : Measurable (fun w => DPath.ofContinuous (g w i)) := by
    letI : MeasurableSpace C(Window (horizon i),Little H (-loss i)) := borel _
    letI : BorelSpace C(Window (horizon i),Little H (-loss i)) := ⟨rfl⟩
    refine DPath.continuous_ofContinuous.measurable.comp (f := fun w => g w i) ?_
    obtain ⟨d,hd⟩ := window_embedding (E := Little H (-loss i)) (horizon_pos i).le
    apply hd.measurable_comp_iff.mp
    apply measurable_pi_lambda
    intro j
    apply TorusDist.little_measurable (loss_pos i).le
    simpa only [Function.comp_def,hg] using (hm _ (d j).property.1).comp hf
  let Y : FieldVersions H W := {
    diagonal := fun w i => DPath.ofContinuous (g w i)
    meas := hg'
    cont := fun w i => (g w i).continuous
    agrees := by
      intro w i j t u htu
      have h := classical.injective ((hg w i t).trans (by rw [htu,hg]))
      simpa only [modes_little H (loss_pos _).le] using congrArg modes h }
  refine ⟨Y,?_⟩
  filter_upwards [he] with w hw t ht
  obtain ⟨i,hi,_⟩ := large_window zero_lt_one t
  let u : Window (horizon i) := ⟨t,ht,hi.le⟩
  have hx : D t w = classical (fromLittle H _ (g w i u)) := by
    rw [hg,hw]
    rfl
  rw [hx,FieldVersions.asDual,Y.state_eq _ ht]
  simp only [Function.comp_apply]
  apply congrArg classical
  apply modes_inj
  rw [modes_little H zero_le_one,modes_little H (loss_pos _).le]
  exact Y.coeff_field zero_lt_one w i u

end Kawasaki

