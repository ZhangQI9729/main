import Kawasaki.StepLaw
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! A compact-containment formulation of tightness for variables
on varying probability spaces. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki

def CompactLaw {Ω E : Type} [MeasurableSpace Ω] [TopologicalSpace E] (μ : Measure Ω) (Y : Ω → E) :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ μ.real {w | Y w ∉ K} ≤ ε

def TightFamily {Ω : ℕ → Type} {E : Type} [∀ n, MeasurableSpace (Ω n)] [TopologicalSpace E]
    (μ : ∀ n, Measure (Ω n)) (Y : ∀ n, Ω n → E) :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ n, (μ n).real {w | Y n w ∉ K} ≤ ε

theorem compactLaw_of_charts {Ω E I : Type} [MeasurableSpace Ω] [Countable I]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → E} (hm : Measurable Y) {K : I → Set E} (hc : ∀ i, IsCompact (K i))
    (he : ∀ w, ∃ i, Y w ∈ K i) : CompactLaw μ Y := by
  intro ε hε
  obtain ⟨w0,_⟩ := (ae_of_all μ fun _ => True.intro).exists
  haveI : Nonempty I := ⟨(he w0).choose⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat I
  let A (n : ℕ) := Y ⁻¹' K (f n)
  have hu : ⋃ n, A n = univ := by
    apply eq_univ_of_forall
    intro w
    obtain ⟨i,hi⟩ := he w
    obtain ⟨n,rfl⟩ := hf i
    exact mem_iUnion.mpr ⟨n,hi⟩
  have ht : Tendsto (fun n => μ.real (accumulate A n)) atTop (𝓝 1) := by
    have hs := (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ n, A n))).comp
      (tendsto_measure_iUnion_accumulate (μ := μ) (f := A))
    rw [hu,measure_univ,ENNReal.toReal_one] at hs
    exact hs
  obtain ⟨n,hn⟩ := (ht.eventually (le_mem_nhds (show 1-ε < 1 by linarith))).exists
  let B := ⋃ i ∈ Set.Iic n, K (f i)
  have hb : IsCompact B := (finite_Iic _).isCompact_biUnion (fun i _ => hc (f i))
  refine ⟨B,hb,?_⟩
  have heq : {w | Y w ∉ B} = (accumulate A n)ᶜ := by
    ext w
    simp only [B,mem_setOf_eq,mem_iUnion,mem_Iic,mem_compl_iff,mem_accumulate,A,mem_preimage]
    simp
  rw [heq,measureReal_compl,probReal_univ]
  · linarith
  · exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      (hc (f i)).measurableSet.preimage hm

namespace JumpSystem.Chain
variable {S B Ω E : Type} [Fintype S] [Fintype B] {J : JumpSystem S B} {ℓ : J.Schedule}
    {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S} (h : Chain ℓ μ X)
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem compact_window {T : ℝ} (hT : 0 ≤ T) (F : S → E) : CompactLaw μ (h.window T F) :=
  compactLaw_of_charts μ (h.measurable_window hT F) (stepSet_compact T F)
    fun w => (h.regular w).in_chart T F

end JumpSystem.Chain

theorem TightFamily.laws {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {Y : ∀ n, Ω n → E} (h : TightFamily μ Y) (hm : ∀ n, Measurable (Y n)) :
    IsTightMeasureSet (Set.range fun n => (μ n).map (Y n)) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases he : ε = ∞
  · exact ⟨∅,isCompact_empty,fun _ _ => he ▸ le_top⟩
  obtain ⟨K,hK,hb⟩ := h _ (ENNReal.toReal_pos hε.ne' he)
  refine ⟨K,hK,?_⟩
  rintro _ ⟨n,rfl⟩
  rw [Measure.map_apply (hm n) hK.measurableSet.compl]
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) he).mp (hb n)

end Kawasaki
