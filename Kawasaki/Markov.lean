import Kawasaki.Past

/-! The finite-dimensional Markov identities imply the Markov property
for the full past σ-field. -/
open MeasureTheory Filter Finset
open scoped ENNReal
noncomputable section
namespace Kawasaki.JumpSystem.RawChain
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    (h : RawChain ℓ μ X)
include h

theorem markov_cylinder {s t : ℝ} (hst : s ≤ t) {A : Set Ω} (ha : A ∈ pastSets X s)
    (f : S → ℝ) :
    ∫ w in A, f (X t w) ∂μ = ∫ w in A, J.P (ℓ.clock t-ℓ.clock s) f (X s w) ∂μ := by
  obtain ⟨D,H,hH,hE⟩ := pastSets_test ha
  let D' := insert s (insert t D)
  have hs : s ∈ D' := by simp [D']
  have ht : t ∈ D' := by simp [D']
  have hd : D ⊆ D' := (subset_insert _ _).trans (subset_insert _ _)
  have he := (h.laws D').markov_le hs ht hst (hH.mono hd le_rfl) f
  have h₁ : ∀ (g : S → ℝ) (r : ℝ),
      (fun w => H (fun u => X u w) * g (X r w)) = A.indicator (fun w => g (X r w)) := by
    intro g r; funext w
    rw [hE]; by_cases hw : w ∈ A <;> simp [hw]
  rw [h₁ f t,h₁ _ s,integral_indicator (h.measurable_pastSets ha),
    integral_indicator (h.measurable_pastSets ha)] at he
  exact he

variable [IsProbabilityMeasure μ]

theorem markov_set {s t : ℝ} (hst : s ≤ t) {A : Set Ω} (ha : MeasurableSet[h.past s] A)
    (f : S → ℝ) :
    ∫ w in A, f (X t w) ∂μ = ∫ w in A, J.P (ℓ.clock t-ℓ.clock s) f (X s w) ∂μ := by
  let g := J.P (ℓ.clock t-ℓ.clock s) f
  have hf := h.integrable_eval t f
  have hg := h.integrable_eval s g
  refine MeasurableSpace.induction_on_inter (m := h.past s)
    (C := fun E _ => (∫ w in E, f (X t w) ∂μ) = ∫ w in E, g (X s w) ∂μ)
    rfl (pastSets_pi X s) ?_ (fun E he => h.markov_cylinder hst he f) ?_ ?_ A ha
  · simp
  · intro E he ih
    have hu := h.markov_cylinder hst (pastSets_univ X s) f
    rw [setIntegral_univ,setIntegral_univ] at hu
    rw [setIntegral_compl (h.past.le s E he) hf,setIntegral_compl (h.past.le s E he) hg,ih,hu]
  · intro E hd hm ih
    have hm' : ∀ n, MeasurableSet (E n) := fun n => h.past.le s _ (hm n)
    rw [integral_iUnion hm' hd hf.integrableOn,integral_iUnion hm' hd hg.integrableOn]
    exact tsum_congr ih

theorem markov {s t : ℝ} (hst : s ≤ t) (f : S → ℝ) :
    μ[(fun w => f (X t w)) | h.past s] =ᵐ[μ]
      (fun w => J.P (ℓ.clock t-ℓ.clock s) f (X s w)) := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (h.past.le s) (h.integrable_eval t f)
    (fun _ _ _ => (h.integrable_eval s _).integrableOn)
    (fun _ ha _ => (h.markov_set hst ha f).symm) ?_).symm
  exact (h.adapted_eval (le_refl s) _).aestronglyMeasurable

end Kawasaki.JumpSystem.RawChain
