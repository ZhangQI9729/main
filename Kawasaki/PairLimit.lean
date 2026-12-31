import Kawasaki.EntropyEstimates

/-! §8. Extract the two laws on a single common realization. The
entropy bound holds on the entire product, before passing to windows. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ η : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (η n)]
    {φ : ℕ → ℕ}
open TopologicalSpace

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem TightFamily.subseq {E : Type} [TopologicalSpace E] {X : ∀ n, Ω n → E}
    (ht : TightFamily μ X) (φ : ℕ → ℕ) :
    TightFamily (Ω := fun n => Ω (φ n)) (fun n => μ (φ n)) (fun n => X (φ n)) := by
  intro ε hε
  obtain ⟨K,hK,he⟩ := ht ε hε
  exact ⟨K,hK,fun n => he (φ n)⟩

theorem BoundedEntropy.extract {E : Type} [TopologicalSpace E] [MetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ∀ n, Ω n → E} (h : BoundedEntropy η μ)
    (ht : TightFamily μ X) (hm : ∀ n, Measurable (X n)) :
    ∃ (φ : ℕ → ℕ) (P Q : ProbabilityMeasure E), StrictMono φ ∧
      WeakLimit (Ω := fun n => Ω (φ n)) (fun n => η (φ n)) (fun n => X (φ n)) (P : Measure E) id ∧
      WeakLimit (Ω := fun n => Ω (φ n)) (fun n => μ (φ n)) (fun n => X (φ n)) (Q : Measure E) id ∧
      (P : Measure E) ≪ (Q : Measure E) ∧
      klDiv (P : Measure E) Q ≤ liminf (fun n => klDiv (η (φ n)) (μ (φ n))) atTop := by
  obtain ⟨ψ,Q,hψ,hq⟩ := ht.extract hm
  obtain ⟨u,P,hu,hp⟩ := ((h.tight ht).subseq ψ).extract (fun n => hm (ψ n))
  have hq' := hq.subseq hu.tendsto_atTop
  have he := hp.entropy hq'
  rw [Measure.map_id,Measure.map_id] at he
  have hac := (klDiv_ne_top_iff.mp (ne_top_of_le_ne_top (h.subseq (ψ ∘ u)).finite he)).1
  exact ⟨ψ ∘ u,P,Q,hψ.comp hu,hp,hq',hac,he⟩

variable {E : ℕ → Type} [∀ i, MetricSpace (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]

theorem BoundedEntropy.product (h : BoundedEntropy η μ) (X : ∀ n, Ω n → ∀ i, E i)
    (hm : ∀ n i, Measurable (fun w => X n w i))
    (hs : ∀ i n, IsSeparable (range fun w => X n w i))
    (ht : ∀ i, TightFamily μ (fun n w => X n w i)) :
    ∃ (φ : ℕ → ℕ) (W : Type) (_ : MeasurableSpace W) (P Q : Measure W)
      (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q) (Y : W → ∀ i, E i),
      StrictMono φ ∧ P ≪ Q ∧
      klDiv P Q ≤ liminf (fun n => klDiv (η (φ n)) (μ (φ n))) atTop ∧
      (∀ i, WeakLimit (Ω := fun n => Ω (φ n)) (fun n => η (φ n))
        (fun n w => X (φ n) w i) P (fun w => Y w i)) ∧
      (∀ i, WeakLimit (Ω := fun n => Ω (φ n)) (fun n => μ (φ n))
        (fun n w => X (φ n) w i) Q (fun w => Y w i)) ∧
      ∀ᵐ w ∂Q, Y w ∈ closure (⋃ n, range (X n)) := by
  let K (i : ℕ) := closure (⋃ n, range fun w => X n w i)
  haveI (i : ℕ) : SecondCountableTopology (K i) :=
    (IsSeparable.iUnion (hs i)).closure.secondCountableTopology
  let Z (n : ℕ) (w : Ω n) (i : ℕ) : K i :=
    ⟨X n w i,subset_closure (mem_iUnion.mpr ⟨n,mem_range_self w⟩)⟩
  have hz (n) : Measurable (Z n) := measurable_pi_lambda _ fun i => (hm n i).subtype_mk
  have hu : TightFamily μ Z :=
    TightFamily.pi fun i => TightFamily.subtype isClosed_closure (ht i)
  obtain ⟨φ,P,Q,hφ,hp,hq,hac,he⟩ := h.extract hu hz
  let Y (z : ∀ i, K i) (i) := (z i).val
  have hy (i) : Continuous (fun z => Y z i) := continuous_subtype_val.comp (continuous_apply _)
  refine ⟨φ,_,_,P.toMeasure,Q.toMeasure,inferInstance,inferInstance,Y,hφ,hac,he,?_,?_,?_⟩
  · exact fun i => hp.mapping (fun z => Y z i) (fun n => hm (φ n) i) (hy i).measurable
      (Eventually.of_forall fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
      (ae_of_all _ fun _ => (hy i).continuousAt)
  · exact fun i => hq.mapping (fun z => Y z i) (fun n => hm (φ n) i) (hy i).measurable
      (Eventually.of_forall fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
      (ae_of_all _ fun _ => (hy i).continuousAt)
  have hc : IsClosed (Y ⁻¹' closure (⋃ n, range (X n))) :=
    isClosed_closure.preimage (continuous_pi hy)
  have hu' := hq.support (A := Y ⁻¹' closure (⋃ n, range (X n))) (fun n w =>
    subset_closure (mem_iUnion.mpr ⟨φ n,mem_range_self w⟩))
  rw [hc.closure_eq] at hu'
  exact hu'

end Kawasaki
