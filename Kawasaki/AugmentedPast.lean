import Kawasaki.ClassicalField

/-! Enlarge each past by ambient measurable null sets without changing the ambient space. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}

def augmentedPast (P : Measure W) (𝓕 : Filtration ℝ m) : Filtration ℝ m where
  seq t := m ⊓ eventuallyMeasurableSpace (𝓕 t) (ae P)
  mono' s t hst := by
    rintro A ⟨ha,B,hb,he⟩
    exact ⟨ha,B,𝓕.mono hst _ hb,he⟩
  le' _ := inf_le_left

omit [IsProbabilityMeasure P] in
theorem augmentedPast.measurable {E : Type} [MeasurableSpace E] {f g : W → E} {t : ℝ}
    (hf : Measurable f) (hg : Measurable[𝓕 t] g) (he : f =ᵐ[P] g) :
    Measurable[augmentedPast P 𝓕 t] f := by
  intro A ha
  refine ⟨hf ha,g ⁻¹' A,hg ha,?_⟩
  filter_upwards [he] with w hw
  exact congrArg (fun v => v ∈ A) hw

theorem OnWindow.augment {N : ℝ → W → ℝ} (h : OnWindow P 𝓕 T N) :
    OnWindow P (augmentedPast P 𝓕) T N := by
  unfold OnWindow at *
  have hm : StronglyAdapted (augmentedPast P 𝓕) (fun t => N (clipTime T t)) :=
    fun t => (h.stronglyAdapted t).mono (by
      intro A ha
      exact ⟨𝓕.le t _ ha,A,ha,EventuallyEq.rfl⟩)
  refine ⟨hm,fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((augmentedPast P 𝓕).le s)
    (h.integrable t) (fun _ _ _ => (h.integrable s).integrableOn) ?_
      (hm s).aestronglyMeasurable).symm
  rintro A ⟨_,B,hb,he⟩ _
  rw [setIntegral_congr_set he,setIntegral_congr_set he]
  exact h.setIntegral_eq hst hb

theorem SquareMartingale.augment {N : ℝ → W → ℝ} (h : SquareMartingale P 𝓕 T N) :
    SquareMartingale P (augmentedPast P 𝓕) T N :=
  ⟨h.zero,h.cont,h.mart.augment,h.square⟩

theorem LinearBracket.augment {N N' : ℝ → W → ℝ} {c : ℝ} (h : LinearBracket P 𝓕 T N N' c) :
    LinearBracket P (augmentedPast P 𝓕) T N N' c :=
  ⟨h.left.augment,h.right.augment,h.product.augment⟩

end Kawasaki

