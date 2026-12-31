import Kawasaki.ChangedChain

/-! §8 l:entropy-transfer, including outer probabilities for
pathwise suprema and the iterated limit of the drift. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ η : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (η n)]
    {φ : ℕ → ℕ}

def BoundedEntropy (η μ : ∀ n, Measure (Ω n)) :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n, klDiv (η n) (μ n) ≤ C

namespace BoundedEntropy
variable (h : BoundedEntropy η μ)
include h
omit [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (η n)] in
theorem subseq (φ : ℕ → ℕ) :
    BoundedEntropy (Ω := fun n => Ω (φ n)) (fun n => η (φ n)) (fun n => μ (φ n)) := by
  obtain ⟨C,hC,he⟩ := h
  exact ⟨C,hC,fun n => he (φ n)⟩

omit [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (η n)] in
theorem finite : liminf (fun n => klDiv (η n) (μ n)) atTop ≠ ∞ := by
  obtain ⟨C,hC,he⟩ := h
  exact ne_top_of_le_ne_top hC ((liminf_le_liminf (Eventually.of_forall he)).trans_eq
    (tendsto_const_nhds (x := C)).liminf_eq)

theorem threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (A : Set (Ω n)), (μ n).real A ≤ δ → (η n).real A < ε := by
  obtain ⟨C,hC,he⟩ := h
  obtain ⟨δ,hd,hh⟩ := entropy_threshold.{0} C.toReal ε hε
  refine ⟨δ,hd,fun n A hA => ?_⟩
  have ht := hh (η n) (μ n) (ne_top_of_le_ne_top hC (he n))
    (ENNReal.toReal_mono hC (he n)) _ (measurableSet_toMeasurable (μ n) A)
  rw [measureReal_def,measure_toMeasurable] at ht
  exact (measureReal_mono (subset_toMeasurable (μ n) A)).trans_lt (ht hA)

theorem tight {E : Type} [TopologicalSpace E] {X : ∀ n, Ω n → E}
    (ht : TightFamily μ X) : TightFamily η X := by
  intro ε hε
  obtain ⟨δ,hd,hh⟩ := h.threshold hε
  obtain ⟨K,hK,he⟩ := ht δ hd
  exact ⟨K,hK,fun n => (hh n _ (he n)).le⟩

theorem transfer {I : Type} {l : Filter I} (i : I → ℕ) (A : ∀ j, Set (Ω (i j)))
    (ht : Tendsto (fun j => (μ (i j)).real (A j)) l (𝓝 0)) :
    Tendsto (fun j => (η (i j)).real (A j)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨δ,hd,hh⟩ := h.threshold hε
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact hh _ _ hj.le

end BoundedEntropy

theorem WeakLimit.entropy {W V E : Type} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace W] [MeasurableSpace V]
    {P : Measure W} {Q : Measure V} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ∀ n, Ω n → E} {Y : W → E} {Z : V → E}
    (hp : WeakLimit η X P Y) (hq : WeakLimit μ X Q Z) :
    klDiv (P.map Y) (Q.map Z) ≤ liminf (fun n => klDiv (η n) (μ n)) atTop := by
  letI := TopologicalSpace.metrizableSpaceMetric E
  exact (weak_entropy_liminf hp.tendsto hq.tendsto).trans
    (liminf_le_liminf (Eventually.of_forall fun n => entropy_map_le (P := η n) (Q := μ n)
      (hp.meas n)))

end Kawasaki
