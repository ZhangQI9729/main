import Kawasaki.ContinuousLimit
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Sequential Prokhorov extraction on a countable product. We use
the metrizable weak topology only over separable spaces. -/
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]

theorem TightFamily.extract {E : Type} [TopologicalSpace E] [MetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ∀ n, Ω n → E} (h : TightFamily μ X) (hm : ∀ n, Measurable (X n)) :
    ∃ (φ : ℕ → ℕ) (P : ProbabilityMeasure E), StrictMono φ ∧
      WeakLimit (Ω := fun n => Ω (φ n)) (fun n => μ (φ n)) (fun n => X (φ n)) (P : Measure E) id := by
  letI := metrizableSpaceMetric E
  let A n := probLaw (μ n) (hm n)
  have hc : IsCompact (closure (range A)) := by
    apply isCompact_closure_of_isTightMeasureSet
    have he : {x | ∃ ν ∈ range A, (ν : Measure E) = x} = range fun n => (μ n).map (X n) := by
      ext ν
      constructor
      · rintro ⟨_,⟨n,rfl⟩,rfl⟩
        exact ⟨n,rfl⟩
      rintro ⟨n,rfl⟩
      exact ⟨_,mem_range_self n,rfl⟩
    rw [he]
    exact h.laws hm
  obtain ⟨P,_,φ,hφ,hP⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨φ,P,hφ,fun n => hm (φ n),measurable_id,?_⟩
  have he : probLaw (P : Measure E) (measurable_id (α := E)) = P :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [he]
  exact hP

theorem TightFamily.pi {E : ℕ → Type} [∀ i, TopologicalSpace (E i)]
    {X : ∀ n, Ω n → ∀ i, E i} (h : ∀ i, TightFamily μ (fun n w => X n w i)) :
    TightFamily μ X := by
  intro ε hε
  obtain ⟨u,hu,c,hu',hcu⟩ := posSumOfEncodable hε ℕ
  choose K hk hK using fun i => h i _ (hu i)
  refine ⟨_,isCompact_univ_pi hk,fun n => ?_⟩
  refine (countable_union_bound (fun i => {w | X n w i ∉ K i}) hu'.summable ?_
    (fun i => hK i n)).trans (hu'.tsum_eq.le.trans hcu)
  intro w hw
  by_contra! he
  exact hw (fun i _ => by simpa using he i)

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem TightFamily.subtype {E : Type} [TopologicalSpace E] {A : Set E} (ha : IsClosed A)
    {X : ∀ n, Ω n → A} (h : TightFamily μ (fun n w => (X n w).val)) : TightFamily μ X := by
  intro ε hε
  obtain ⟨K,hk,hK⟩ := h _ hε
  exact ⟨_,ha.isClosedEmbedding_subtypeVal.isCompact_preimage hk,hK⟩

end Kawasaki
