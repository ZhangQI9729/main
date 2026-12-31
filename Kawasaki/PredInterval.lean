import Kawasaki.JumpMeasures

/-! The predictable generators restricted to (u,b] all have a
single start time s ∈ [u,b] and an event known at s. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
open PredSpace
variable {Ω : Type} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ m}
    {a u b s : ℝ} {A : Set (PredSpace 𝓕 a)} {D : Set Ω}

def OnInterval (𝓕 : Filtration ℝ m) (a u b : ℝ) (A : Set (PredSpace 𝓕 a))
    (s : ℝ) (D : Set Ω) : Prop :=
  ∀ t ∈ Set.Ioc u b, ∀ w, atTime 𝓕 a t w ∈ A ↔ s < t ∧ w ∈ D

theorem interval_basic (hau : a ≤ u) (hub : u ≤ b) (ha : A ∈ basis 𝓕 a) :
    ∃ s ∈ Set.Icc u b, ∃ D, MeasurableSet[𝓕 s] D ∧ OnInterval 𝓕 a u b A s D := by
  rcases ha with ⟨D,_,rfl⟩|⟨i,D,hD,rfl⟩
  · refine ⟨b,⟨hub,le_rfl⟩,Set.univ,.univ,fun t ht w => ?_⟩
    simp [atTime_first,not_le.mpr (hau.trans_lt ht.1),not_lt.mpr ht.2]
  by_cases hi : i.val ≤ b
  · refine ⟨max u i.val,⟨le_max_left _ _,max_le hub hi⟩,D,𝓕.mono (le_max_right _ _) _ hD,fun t ht w => ?_⟩
    simp [atTime_tail,ht.1]
  refine ⟨b,⟨hub,le_rfl⟩,Set.univ,.univ,fun t ht w => ?_⟩
  simp [atTime_tail,not_lt.mpr (ht.2.trans (le_of_not_ge hi)),not_lt.mpr ht.2]

variable {S B : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {μ : Measure Ω} {X : ℝ → Ω → S}
    {G : S → S → ℝ}

namespace Chain
variable (h : Chain ℓ μ X)
    (hp : ∀ x y, 0 ≤ G x y) (hg : ∀ x, G x x = 0)
    {C : Set (PredSpace h.past a)} (hc : MeasurableSet C)
    (hs : s ∈ Set.Icc u b) (he : OnInterval h.past a u b C s D)
include hp hc hs he

theorem atoms_interval (w : Ω) :
    (h.atoms a u b G w).real C = D.indicator (h.stateSum s b G) w := by
  classical
  rw [← integral_indicator_one hc,h.atoms_integral hp w (measurable_one.indicator hc)]
  by_cases hw : w ∈ D
  · rw [Set.indicator_of_mem hw,StepPath.jumpSum,stateSum,StepPath.jumpSum]
    symm
    apply sum_subset_zero_on_sdiff ((h.regular w).jumps_subset hs.1 (le_refl b))
    · intro t ht
      obtain ⟨ht1,ht2⟩ := mem_sdiff.mp ht
      have hu := (h.regular w).mem_jumps.mp ht1
      have hn : ¬s < t := fun hst => ht2 ((h.regular w).mem_jumps.mpr ⟨⟨hst,hu.1.2⟩,hu.2⟩)
      rw [Set.indicator_of_notMem (mt (he t hu.1 w).mp (fun h => hn h.1)),mul_zero]
    · intro t ht
      have hu := (h.regular w).mem_jumps.mp ht
      rw [Set.indicator_of_mem ((he t ⟨hs.1.trans_lt hu.1.1,hu.1.2⟩ w).mpr ⟨hu.1.1,hw⟩),
        Pi.one_apply,mul_one]
  · rw [Set.indicator_of_notMem hw,StepPath.jumpSum]
    apply sum_eq_zero
    intro t ht
    have hu := (h.regular w).mem_jumps.mp ht
    rw [Set.indicator_of_notMem (mt (he t hu.1 w).mp (fun h => hw h.2)),mul_zero]

include hg in
theorem costs_interval (w : Ω) :
    (h.costs a u b G w).real C = D.indicator (occupation X (J.diagonal G) s b) w := by
  classical
  rw [← integral_indicator_one hc,h.costs_integral hp hg w (measurable_one.indicator hc)]
  by_cases hw : w ∈ D
  · rw [Set.indicator_of_mem hw,occupation,intervalIntegral.integral_of_le hs.2]
    have hsub : Set.Ioc s b ⊆ Set.Ioc u b := Set.Ioc_subset_Ioc_left hs.1
    trans ∫ t in Set.Ioc u b, (Set.Ioc s b).indicator (fun r => J.diagonal G (X r w)) t
    swap
    · rw [setIntegral_indicator measurableSet_Ioc,Set.inter_eq_self_of_subset_right hsub]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp [Set.indicator,he t ht w,hw,ht.2]
  · rw [Set.indicator_of_notMem hw]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    simp [Set.indicator,he t ht w,hw]

end Chain
end Kawasaki.JumpSystem

