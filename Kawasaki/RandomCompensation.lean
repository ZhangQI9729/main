import Kawasaki.PredInterval

/-! Equality of the two expected random measures on the full
predictable σ-field. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem.Chain
open PredSpace
variable {Ω S B : Type} [Fintype S] [Fintype B] [Nonempty S] {J : JumpSystem S B}
    {m : MeasurableSpace Ω} {ℓ : J.Schedule} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → S} {G : S → S → ℝ} {a u b s : ℝ}
    (h : Chain ℓ μ X)
    (hp : ∀ x y, 0 ≤ G x y) (hg : ∀ x, G x x = 0) (hr : ℓ.Runs u)
include hp hg hr

theorem interval_compare {A : Set (PredSpace h.past a)} (ha : MeasurableSet A)
    (hs : s ∈ Set.Icc u b) {D : Set Ω} (hD : MeasurableSet[h.past s] D)
    (he : OnInterval h.past a u b A s D) :
    CompareOn (h.past b) μ (h.atoms a u b G) (h.costs a u b G) A := by
  have h1 := funext (h.atoms_interval hp ha hs he)
  have h2 := funext (h.costs_interval hp hg ha hs he)
  have hd := h.past.mono hs.2 _ hD
  have hd' := h.past.le b _ hd
  constructor
  · rw [h1]; exact (h.stateSum_adapted hs.2 _ hg).indicator hd
  · rw [h2]; exact (h.occupation_adapted _ _ _ hs.2).measurable.indicator hd
  · rw [h1]; exact (h.stateSum_allLp hs.2 _ hg).integrable.indicator hd'
  · rw [h2]; exact (h.occupation_integrable _ _ _).indicator hd'
  · rw [h1,h2,integral_indicator hd',integral_indicator hd']
    exact h.state_compensation (hr.later hs.1) hs.2 hD G hg

theorem compensation (hau : a ≤ u) (hub : u ≤ b) :
    Compensates (h.past b) μ (h.atoms a u b G) (h.costs a u b G) := by
  apply compare_generate (h.past.le b) (generated h.past a) (pi_basis _ _)
  · intro A ha
    obtain ⟨s,hs,D,hD,he⟩ := interval_basic hau hub ha
    exact h.interval_compare hp hg hr (MeasurableSpace.measurableSet_generateFrom ha) hs hD he
  · exact h.interval_compare hp hg hr MeasurableSet.univ (s := u) ⟨le_rfl,hub⟩
      MeasurableSet.univ fun t ht w => by simp [ht.1]

end Kawasaki.JumpSystem.Chain

