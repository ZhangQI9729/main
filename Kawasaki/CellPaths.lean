import Kawasaki.PathTopologies

/-! Finite step paths with arbitrary values in a metric space, allowing a separate value at the endpoint. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T r s : ℝ} {E : Type} [MetricSpace E]
variable {ι : Type} [Fintype ι] {u v : ι → Window T} {d : ℝ}

theorem cell_right (u : ι → Window T) (t : Window T) :
    ∀ᶠ x in 𝓝[≥] t, cell u x = cell u t := by
  have hi : ∀ᶠ x in 𝓝[≥] t, ∀ i, u i ≤ x ↔ u i ≤ t := by
    apply eventually_all.mpr
    intro i
    rcases le_or_gt (u i) t with h|h
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact iff_of_true (h.trans hx) h
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with x hx
    exact iff_of_false (not_le_of_gt hx) h.not_ge
  rcases t.property.2.eq_or_lt with h|h
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have he : x = t := le_antisymm (show (x:ℝ) ≤ t from x.property.2.trans_eq h.symm) hx
    rw [he]
  have ht := (continuous_subtype_val (p := fun y : ℝ => y ∈ Window T)).tendsto t
  filter_upwards [hi,mem_nhdsWithin_of_mem_nhds (ht (gt_mem_nhds h))] with x hx hx'
  have h' : (x:ℝ) < T := hx'
  exact Prod.ext (Set.ext hx) (by simp [cell,h.ne,h'.ne])

theorem cell_left (u : ι → Window T) (t : Window T) :
    ∀ᶠ x in 𝓝[<] t, cell u x = ({i | u i < t},false) := by
  have hi : ∀ᶠ x in 𝓝[<] t, ∀ i, u i ≤ x ↔ u i < t := by
    apply eventually_all.mpr
    intro i
    rcases lt_or_ge (u i) t with h|h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (le_mem_nhds h)] with x hx
      exact iff_of_true hx h
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact iff_of_false (not_le_of_gt (lt_of_lt_of_le hx h)) h.not_gt
  filter_upwards [hi,self_mem_nhdsWithin] with x hx hx'
  have h' : (x:ℝ) < T := lt_of_lt_of_le hx' t.property.2
  exact Prod.ext (Set.ext hx) (by simp [cell,h'.ne])

def cellPath (u : ι → Window T) (F : Set ι × Bool → E) : DPath T E where
  val := F ∘ cell u
  right t := tendsto_const_nhds.congr' ((cell_right u t).mono fun _ h => congrArg F h.symm)
  left t := ⟨F ({i | u i < t},false),tendsto_const_nhds.congr'
    ((cell_left u t).mono fun _ h => congrArg F h.symm)⟩
  bounded := (Set.finite_range F).isBounded.subset (range_comp_subset_range _ _)

end Kawasaki.DPath

