import Kawasaki.StateCompensation
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! A type synonym with the predictable σ-field, to compare random
measures on the same measurable space as Mathlib's IsPredictable. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {Ω : Type} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ m) (a : ℝ)

def PredSpace (_𝓕 : Filtration ℝ m) (a : ℝ) := Set.Ici a × Ω

namespace PredSpace

instance instMeasurableSpace : MeasurableSpace (PredSpace 𝓕 a) :=
  (afterStart 𝓕 a).predictable

def first (A : Set Ω) : Set (PredSpace 𝓕 a) := {(⊥ : Set.Ici a)} ×ˢ A
def tail (i : Set.Ici a) (A : Set Ω) : Set (PredSpace 𝓕 a) := Set.Ioi i ×ˢ A

def basis : Set (Set (PredSpace 𝓕 a)) :=
  {s | ∃ A, MeasurableSet[𝓕 a] A ∧ s = first 𝓕 a A} ∪
  {s | ∃ i : Set.Ici a, ∃ A, MeasurableSet[𝓕 i.val] A ∧ s = tail 𝓕 a i A}

theorem generated : instMeasurableSpace 𝓕 a = MeasurableSpace.generateFrom (basis 𝓕 a) := rfl

theorem pi_basis : IsPiSystem (basis 𝓕 a) := by
  rintro _ (⟨A,hA,rfl⟩|⟨i,A,hA,rfl⟩) _ (⟨B,hB,rfl⟩|⟨j,B,hB,rfl⟩) h
  · refine .inl ⟨A ∩ B,hA.inter hB,?_⟩
    ext ⟨t,w⟩
    change ((t = ⊥ ∧ w ∈ A) ∧ (t = ⊥ ∧ w ∈ B)) ↔ (t = ⊥ ∧ w ∈ A ∧ w ∈ B)
    tauto
  · obtain ⟨⟨t,w⟩,⟨he,_⟩,ht,_⟩ := h
    exact ((Set.mem_singleton_iff.mp he) ▸ ht : j < ⊥).not_ge bot_le |>.elim
  · obtain ⟨⟨t,w⟩,⟨ht,_⟩,he,_⟩ := h
    exact ((Set.mem_singleton_iff.mp he) ▸ ht : i < ⊥).not_ge bot_le |>.elim
  · refine .inr ⟨max i j,A ∩ B,(𝓕.mono (show i.val ≤ (max i j).val from le_max_left _ _) _ hA).inter
      (𝓕.mono (show j.val ≤ (max i j).val from le_max_right _ _) _ hB),?_⟩
    ext ⟨t,w⟩
    change ((i < t ∧ w ∈ A) ∧ (j < t ∧ w ∈ B)) ↔ (max i j < t ∧ w ∈ A ∧ w ∈ B)
    rw [max_lt_iff]
    tauto

def atTime (t : ℝ) (w : Ω) : PredSpace 𝓕 a :=
  ((⟨max a t,Set.mem_Ici.mpr (le_max_left _ _)⟩ : Set.Ici a),w)

theorem atTime_first (t : ℝ) (w : Ω) (A : Set Ω) :
    atTime 𝓕 a t w ∈ first 𝓕 a A ↔ t ≤ a ∧ w ∈ A := by
  change ((⟨max a t,Set.mem_Ici.mpr (le_max_left _ _)⟩ : Set.Ici a) = ⊥ ∧ w ∈ A) ↔ _
  rw [Subtype.ext_iff]
  exact and_congr_left' max_eq_left_iff

theorem atTime_tail (t : ℝ) (w : Ω) (i : Set.Ici a) (A : Set Ω) :
    atTime 𝓕 a t w ∈ tail 𝓕 a i A ↔ i.val < t ∧ w ∈ A := by
  change (i.val < max a t ∧ w ∈ A) ↔ _
  rw [lt_max_iff,or_iff_right (not_lt.mpr (Set.mem_Ici.mp i.property))]

theorem measurable_atTime : Measurable (fun p : Ω × ℝ => atTime 𝓕 a p.2 p.1) := by
  apply measurable_generateFrom (s := basis 𝓕 a)
  rintro _ (⟨A,hA,rfl⟩|⟨i,A,hA,rfl⟩)
  · simp only [Set.preimage,atTime_first]
    exact (measurableSet_le measurable_snd measurable_const).inter ((𝓕.le _ _ hA).preimage measurable_fst)
  · simp only [Set.preimage,atTime_tail]
    exact (measurableSet_lt measurable_const measurable_snd).inter ((𝓕.le _ _ hA).preimage measurable_fst)

theorem measurable_time (w : Ω) : Measurable (fun t => atTime 𝓕 a t w) :=
  (measurable_atTime 𝓕 a).comp (measurable_const.prodMk measurable_id)

def lift (f : ℝ → Ω → ℝ) : PredSpace 𝓕 a → ℝ :=
  fun p : Set.Ici a × Ω => f p.1 p.2

theorem lift_atTime (f : ℝ → Ω → ℝ) {t : ℝ} (ht : a ≤ t) (w : Ω) :
    lift 𝓕 a f (atTime 𝓕 a t w) = f t w := by simp only [lift,atTime,max_eq_right ht]

end PredSpace

def Pred (f : ℝ → Ω → ℝ) : Prop := Measurable (PredSpace.lift 𝓕 a f)

theorem pred_iff (f : ℝ → Ω → ℝ) :
    Pred 𝓕 a f ↔ IsPredictable (afterStart 𝓕 a) (fun t => f t.val) := by
  rw [IsPredictable,stronglyMeasurable_iff_measurable]
  rfl

end Kawasaki.JumpSystem

