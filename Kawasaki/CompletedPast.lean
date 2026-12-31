import Kawasaki.PastLimit

/-! Full completion by all null sets of the ambient measure, with
preservation of martingale identities under the canonical projection. -/
open MeasureTheory Filter Set
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] (P : Measure W) (𝓕 : Filtration ℝ m)

def project : NullMeasurableSpace W P → W := fun w => w

def completedPast : Filtration ℝ (inferInstance : MeasurableSpace (NullMeasurableSpace W P)) where
  seq t := eventuallyMeasurableSpace (𝓕 t) (ae P)
  mono' s t hst := by
    rintro A ⟨B,hb,he⟩
    exact ⟨B,𝓕.mono hst _ hb,he⟩
  le' t := by
    rintro A ⟨B,hb,he⟩
    exact ⟨B,𝓕.le t _ hb,he⟩

theorem project_preserving : MeasurePreserving (project P) P.completion P := by
  have hm : Measurable (project P) := fun _ hs => hs.nullMeasurableSet
  refine ⟨hm,?_⟩
  ext A hA
  rw [Measure.map_apply hm hA]
  rfl

theorem project_past (t : ℝ) : @Measurable _ _ (completedPast P 𝓕 t) (𝓕 t) (project P) :=
  fun _ h => ⟨_,h,EventuallyEq.rfl⟩

theorem project_setIntegral {A : Set W} (ha : MeasurableSet A) {f : W → ℝ} (hi : Integrable f P) :
    (∫ w in project P ⁻¹' A, f (project P w) ∂P.completion) = ∫ w in A, f w ∂P := by
  have he := project_preserving P
  have h : AEStronglyMeasurable f (P.completion.map (project P)) :=
    he.map_eq.symm ▸ hi.aestronglyMeasurable
  have h' := setIntegral_map ha h he.measurable.aemeasurable
  rw [he.map_eq] at h'
  exact h'.symm

instance completion_probability [IsProbabilityMeasure P] : IsProbabilityMeasure P.completion :=
  ⟨measure_univ (μ := P)⟩

variable {P 𝓕} [IsProbabilityMeasure P] {M : ℝ → W → ℝ}

theorem completed_martingale (h : Martingale M 𝓕 P) :
    Martingale (fun t => M t ∘ project P) (completedPast P 𝓕) P.completion := by
  have hm : StronglyAdapted (completedPast P 𝓕) (fun t => M t ∘ project P) :=
    fun t => (h.stronglyAdapted t).comp_measurable (project_past P 𝓕 t)
  have hi (t) : Integrable (M t ∘ project P) P.completion :=
    ((project_preserving P).integrable_comp (h.integrable t).aestronglyMeasurable).mpr (h.integrable t)
  refine ⟨hm,fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((completedPast P 𝓕).le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (hm s).aestronglyMeasurable).symm
  rintro A ⟨B,hb,he⟩ _
  have he' : A =ᵐ[P.completion] project P ⁻¹' B := he
  have hb' := 𝓕.le s B hb
  rw [setIntegral_congr_set he',setIntegral_congr_set he']
  exact (project_setIntegral P hb' (h.integrable s)).trans
    ((h.setIntegral_eq hst hb).trans (project_setIntegral P hb' (h.integrable t)).symm)

end Kawasaki
