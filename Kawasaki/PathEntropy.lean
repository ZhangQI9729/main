import Kawasaki.Entropy
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Tight

/-! §8. A common path kernel started at a prescribed point. The output may be
a path or any observation that retains the initial state. -/
open MeasureTheory InformationTheory Filter Set
open scoped ENNReal Topology

namespace Kawasaki
section PathKernel
variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {π μ : Measure S} [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    {K : S → Measure Ω} {Y : Ω → S}

theorem initial_density (h : π ≪ μ) (hk : Measurable K) (hy : Measurable Y)
    (h0 : ∀ x, ∀ᵐ w ∂K x, Y w = x) :
    (μ.bind K).withDensity (π.rnDeriv μ ∘ Y) = π.bind K := by
  apply Measure.ext
  intro s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    Measure.lintegral_bind hk.aemeasurable
      ((((π.measurable_rnDeriv μ).comp hy).indicator hs).aemeasurable),
    Measure.bind_apply hs hk.aemeasurable,
    ← lintegral_rnDeriv_mul (f := fun a => K a s) h (((Measure.measurable_coe hs).comp hk).aemeasurable)]
  apply lintegral_congr
  intro x
  rw [← setLIntegral_const, ← lintegral_indicator hs]
  apply lintegral_congr_ae
  filter_upwards [h0 x] with w hw
  by_cases hw' : w ∈ s <;> simp [hw',hw]

variable [∀ x, IsProbabilityMeasure (K x)]

theorem path_entropy (h : π ≪ μ) (hk : Measurable K) (hy : Measurable Y)
    (h0 : ∀ x, ∀ᵐ w ∂K x, Y w = x) :
    ((π.bind K).rnDeriv (μ.bind K) =ᵐ[μ.bind K] π.rnDeriv μ ∘ Y) ∧
    klDiv (π.bind K) (μ.bind K) = klDiv π μ := by
  haveI : IsProbabilityMeasure (μ.bind K) :=
    isProbabilityMeasure_bind hk.aemeasurable (ae_of_all _ fun _ => inferInstance)
  haveI : IsProbabilityMeasure (π.bind K) :=
    isProbabilityMeasure_bind hk.aemeasurable (ae_of_all _ fun _ => inferInstance)
  have hrewrite := initial_density h hk hy h0
  have ha : π.bind K ≪ μ.bind K := by
    rw [← hrewrite]
    exact withDensity_absolutelyContinuous _ _
  have hd : (π.bind K).rnDeriv (μ.bind K) =ᵐ[μ.bind K] (π.rnDeriv μ ∘ Y) := by
    rw [← hrewrite]
    exact Measure.rnDeriv_withDensity _ ((π.measurable_rnDeriv μ).comp hy)
  refine ⟨hd, ?_⟩
  rw [klDiv_eq_lintegral_klFun, klDiv_eq_lintegral_klFun, if_pos ha, if_pos h]
  let f (x : S) := ENNReal.ofReal (klFun (π.rnDeriv μ x).toReal)
  have hf : Measurable f := by unfold f; fun_prop
  calc
    _ = ∫⁻ w, f (Y w) ∂μ.bind K := by
      apply lintegral_congr_ae
      filter_upwards [hd] with w hw
      rw [hw]
      rfl
    _ = ∫⁻ x, f x ∂μ := by
      rw [Measure.lintegral_bind (f := fun w => f (Y w)) hk.aemeasurable (hf.comp hy).aemeasurable]
      apply lintegral_congr
      intro x
      calc
        _ = ∫⁻ _w, f x ∂K x :=
          lintegral_congr_ae ((h0 x).mono fun _ hw => congrArg f hw)
        _ = f x := by simp
end PathKernel

/-- §8, l:entropy-transfer (ii). No injectivity of the field map is needed. -/
theorem tight_transfer {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    (P Q : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] (X : ∀ i, Ω i → E) (hx : ∀ i, Measurable (X i))
    (h : ∀ i, klDiv (P i) (Q i) ≠ ∞) {C : ℝ}
    (hC : ∀ i, (klDiv (P i) (Q i)).toReal ≤ C)
    (ht : IsTightMeasureSet (range fun i => (Q i).map (X i))) :
    IsTightMeasureSet (range fun i => (P i).map (X i)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht ⊢
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hn
  · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  obtain ⟨δ,hδ,htδ⟩ := entropy_threshold C ε.toReal (ENNReal.toReal_pos hε.ne' hn)
  obtain ⟨A,hA,hQA⟩ := ht (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  refine ⟨A,hA,?_⟩
  rintro _ ⟨i,rfl⟩
  have hq := hQA _ ⟨i, rfl⟩
  have hm := hA.isClosed.measurableSet.compl
  rw [Measure.map_apply (hx i) hm] at hq ⊢
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hn).mp
  exact (htδ _ _ (h i) (hC i) _ ((hx i) hm) (ENNReal.toReal_le_of_le_ofReal hδ.le hq)).le

/-- The order is first large cutoff J and then large lattice size n depending on J. -/
theorem iterated_event_transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P Q : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (Q n)] (s : ℕ → ∀ n, Set (Ω n))
    (hs : ∀ J n, MeasurableSet (s J n)) (h : ∀ n, klDiv (P n) (Q n) ≠ ∞)
    {C : ℝ} (hC : ∀ n, (klDiv (P n) (Q n)).toReal ≤ C)
    (hq : ∀ δ : ℝ, 0 < δ → ∀ᶠ J in atTop, ∀ᶠ n in atTop, (Q n).real (s J n) < δ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop, ∀ᶠ n in atTop, (P n).real (s J n) < ε := by
  intro ε hε
  obtain ⟨δ,hδ,ht⟩ := entropy_threshold C ε hε
  filter_upwards [hq δ hδ] with J hJ
  filter_upwards [hJ] with n hn
  exact ht _ _ (h n) (hC n) _ (hs J n) hn.le

end Kawasaki
