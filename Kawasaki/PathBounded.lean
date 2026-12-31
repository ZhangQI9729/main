import Kawasaki.PathCuts

/-! The stored boundedness condition follows from right continuity and left limits on the compact interval. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T r s : ℝ} {E : Type} [MetricSpace E]

theorem cadlag_bounded {x : Window T → E} (hr : ∀ t, ContinuousWithinAt x (Ici t) t)
    (hl : ∀ t, ∃ y, Tendsto x (𝓝[<] t) (𝓝 y)) : Bornology.IsBounded (range x) := by
  obtain ⟨S,hS⟩ := finite_marks hr hl zero_lt_one
  let tag (t : Window T) : Set S := {i | i.val ≤ t}
  let F (p : Set S) := x '' (tag ⁻¹' {p})
  have hb (p : Set S) : Bornology.IsBounded (F p) := by
    refine Metric.isBounded_iff.mpr ⟨1,?_⟩
    rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩
    have he : tag t = tag u := (show tag t = p from ht).trans (show tag u = p from hu).symm
    exact (hS t u fun c hc => Set.ext_iff.mp he ⟨c,hc⟩).le
  refine (Bornology.isBounded_iUnion.mpr hb).subset ?_
  rintro _ ⟨t,rfl⟩
  exact Set.mem_iUnion.mpr ⟨tag t,t,rfl,rfl⟩

end Kawasaki.DPath

