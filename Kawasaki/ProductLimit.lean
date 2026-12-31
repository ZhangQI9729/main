import Kawasaki.ExtractLaw
import Kawasaki.CTight

/-! Simultaneous extraction on separable supports of the coordinate
laws. Membership in the joint closure retains the relations between
coordinates at every point of continuity. -/
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {E : ℕ → Type} [∀ i, MetricSpace (E i)]

theorem product_limit [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (X : ∀ n, Ω n → ∀ i, E i) (hm : ∀ n i, Measurable (fun w => X n w i))
    (hs : ∀ i n, IsSeparable (range fun w => X n w i))
    (ht : ∀ i, TightFamily μ (fun n w => X n w i)) :
    ∃ (φ : ℕ → ℕ) (W : Type) (_ : MeasurableSpace W) (P : Measure W)
      (_ : IsProbabilityMeasure P) (Y : W → ∀ i, E i), StrictMono φ ∧
      (∀ i, WeakLimit (Ω := fun n => Ω (φ n)) (fun n => μ (φ n))
        (fun n w => X (φ n) w i) P (fun w => Y w i)) ∧
      ∀ᵐ w ∂P, Y w ∈ closure (⋃ n, range (X n)) := by
  let K (i : ℕ) := closure (⋃ n, range fun w => X n w i)
  haveI (i : ℕ) : SecondCountableTopology (K i) :=
    (IsSeparable.iUnion (hs i)).closure.secondCountableTopology
  let Z (n : ℕ) (w : Ω n) (i : ℕ) : K i :=
    ⟨X n w i,subset_closure (mem_iUnion.mpr ⟨n,mem_range_self w⟩)⟩
  have hz (n) : Measurable (Z n) :=
    measurable_pi_lambda _ fun i => (hm n i).subtype_mk
  have hu : TightFamily μ Z :=
    TightFamily.pi fun i => TightFamily.subtype isClosed_closure (ht i)
  obtain ⟨φ,P,hφ,hl⟩ := hu.extract hz
  let Y (z : ∀ i, K i) (i) := (z i).val
  have hy (i) : Continuous (fun z => Y z i) :=
    continuous_subtype_val.comp (continuous_apply _)
  refine ⟨φ,_,_,P.toMeasure,inferInstance,Y,hφ,fun i => ?_,?_⟩
  · exact hl.mapping (fun z => Y z i) (fun n => hm (φ n) i) (hy i).measurable
      (Eventually.of_forall fun _ => ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
      (ae_of_all _ fun _ => (hy i).continuousAt)
  have hc : IsClosed (Y ⁻¹' closure (⋃ n, range (X n))) :=
    isClosed_closure.preimage (continuous_pi hy)
  have he := hl.support (A := Y ⁻¹' closure (⋃ n, range (X n))) (fun n w =>
    subset_closure (mem_iUnion.mpr ⟨φ n,mem_range_self w⟩))
  rw [hc.closure_eq] at he
  exact he

theorem JumpSystem.Chain.separable_window {S B W A : Type} [Fintype S] [Fintype B]
    {J : JumpSystem S B} {ℓ : J.Schedule} [MeasurableSpace W] {P : Measure W}
    {U : ℝ → W → S} (h : Chain ℓ P U) [NormedAddCommGroup A] [NormedSpace ℝ A]
    (T : ℝ) (F : S → A) : IsSeparable (range (h.window T F)) := by
  refine (IsSeparable.iUnion (fun p => (stepSet_compact T F p).isSeparable)).mono ?_
  rintro _ ⟨w,rfl⟩
  exact mem_iUnion.mpr ((h.regular w).in_chart T F)

end Kawasaki
