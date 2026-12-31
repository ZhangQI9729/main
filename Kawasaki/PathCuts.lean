import Kawasaki.PathMetric
import Kawasaki.Knots

/-! Every càdlàg function has arbitrarily fine finite step partitions, with the final time as its own cell. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T r s : ℝ} {E : Type} [MetricSpace E]

variable {x : Window T → E}
    (hr : ∀ t, ContinuousWithinAt x (Ici t) t)
    (hl : ∀ t, ∃ y, Tendsto x (𝓝[<] t) (𝓝 y))

include hr hl in
theorem one_mark (a b : Window T) (he : 0 < r) :
    ∃ c : Window T, ∀ᶠ z : Window T × Window T in 𝓝 (a,b),
      (c ≤ z.1 ↔ c ≤ z.2) → dist (x z.1) (x z.2) < r := by
  rcases lt_trichotomy a b with hab|hab|hab
  · obtain ⟨c,hc,hc'⟩ := exists_between hab
    refine ⟨c,?_⟩
    rw [nhds_prod_eq]
    filter_upwards [(eventually_lt_nhds hc).prod_mk (eventually_gt_nhds hc')] with z hz h
    exact (hz.1.not_ge (h.mpr hz.2.le)).elim
  · subst b
    obtain ⟨y,hy⟩ := hl a
    have h₁ := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp (hr a) _ (half_pos he))
    have h₂ := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hy _ (half_pos he))
    refine ⟨a,?_⟩
    rw [nhds_prod_eq]
    filter_upwards [((h₁.and h₂).prod_mk (h₁.and h₂))] with z hz h
    by_cases hu : a ≤ z.1
    · exact lt_of_le_of_lt (dist_triangle_right _ _ (x a)) (by
        linarith [hz.1.1 hu,hz.2.1 (h.mp hu)])
    exact lt_of_le_of_lt (dist_triangle_right _ _ y) (by
      linarith [hz.1.2 (lt_of_not_ge hu),hz.2.2 (lt_of_not_ge (mt h.mpr hu))])
  obtain ⟨c,hc,hc'⟩ := exists_between hab
  refine ⟨c,?_⟩
  rw [nhds_prod_eq]
  filter_upwards [(eventually_gt_nhds hc').prod_mk (eventually_lt_nhds hc)] with z hz h
  exact (hz.2.not_ge (h.mp hz.1.le)).elim

include hr hl in
theorem finite_marks (he : 0 < r) :
    ∃ S : Finset (Window T), ∀ a b : Window T, (∀ c ∈ S, c ≤ a ↔ c ≤ b) →
      dist (x a) (x b) < r := by
  let p (A : Set (Window T × Window T)) := ∃ S : Finset (Window T),
    ∀ z ∈ A, (∀ c ∈ S, c ≤ z.1 ↔ c ≤ z.2) → dist (x z.1) (x z.2) < r
  suffices p univ by
    obtain ⟨S,hS⟩ := this
    exact ⟨S,fun a b => hS (a,b) (mem_univ _)⟩
  refine isCompact_univ.induction_on (p := p) ?_ ?_ ?_ ?_
  · exact ⟨∅,by simp⟩
  · rintro A B h ⟨S,hS⟩
    exact ⟨S,fun z hz => hS z (h hz)⟩
  · rintro A B ⟨S,hS⟩ ⟨U,hU⟩
    refine ⟨S ∪ U,?_⟩
    rintro z (hz|hz) he'
    · exact hS z hz fun c hc => he' c (Finset.mem_union_left _ hc)
    exact hU z hz fun c hc => he' c (Finset.mem_union_right _ hc)
  rintro ⟨a,b⟩ _
  obtain ⟨c,hc⟩ := one_mark hr hl a b he
  rw [nhdsWithin_univ]
  exact ⟨_,hc,{c},fun z hz hm => hz (hm c (Finset.mem_singleton_self _))⟩

end Kawasaki.DPath

