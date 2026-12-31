import Kawasaki.Knots

/-! A compact chart for paths with specified initial and terminal
values, specified increments and separated jump times. -/
open Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki
variable {T d : ℝ} {E : Type} [NormedAddCommGroup E] {m : ℕ}

def stair (T : ℝ) (x y : E) (z : Fin m → E) (u : Fin m → ℝ) (t : Window T) :=
  if (t:ℝ) < T then x + ∑ i, if u i ≤ (t:ℝ) then z i else 0 else y

theorem stair_right (T : ℝ) (x y : E) (z : Fin m → E) (u : Fin m → ℝ) (t : Window T) :
    ContinuousWithinAt (stair T x y z u) (Set.Ici t) t := by
  have hv : Tendsto (fun s : Window T => (s:ℝ)) (𝓝[≥] t) (𝓝 (t:ℝ)) :=
    continuous_subtype_val.continuousWithinAt
  have hj : ∀ᶠ s : Window T in 𝓝[≥] t, ∀ i, u i ≤ (s:ℝ) ↔ u i ≤ t := by
    apply Filter.eventually_all.mpr
    intro i
    rcases le_or_gt (u i) (t:ℝ) with he|he
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact iff_of_true (he.trans hs) he
    filter_upwards [hv.eventually (gt_mem_nhds he)] with s hs
    exact iff_of_false (not_le.mpr hs) he.not_ge
  apply tendsto_nhds_of_eventually_eq
  rcases lt_or_ge (t:ℝ) T with ht|ht
  · filter_upwards [hj,hv.eventually (gt_mem_nhds ht)] with s hs hst
    simp only [stair,if_pos ht,if_pos hst,hs]
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [stair,if_neg ht.not_gt,if_neg (show T ≤ (s:ℝ) from ht.trans hs).not_gt]

theorem stair_left (T : ℝ) (x y : E) (z : Fin m → E) (u : Fin m → ℝ) (t : Window T) :
    ∃ v, Tendsto (stair T x y z u) (𝓝[<] t) (𝓝 v) := by
  have hv : Tendsto (fun s : Window T => (s:ℝ)) (𝓝[<] t) (𝓝 (t:ℝ)) :=
    continuous_subtype_val.continuousWithinAt
  have hj : ∀ᶠ s : Window T in 𝓝[<] t, ∀ i, u i ≤ (s:ℝ) ↔ u i < t := by
    apply Filter.eventually_all.mpr
    intro i
    rcases lt_or_ge (u i) (t:ℝ) with he|he
    · filter_upwards [hv.eventually (le_mem_nhds he)] with s hs
      exact iff_of_true hs he
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact iff_of_false (not_le.mpr (lt_of_lt_of_le hs he)) he.not_gt
  refine ⟨x + ∑ i, if u i < (t:ℝ) then z i else 0, tendsto_nhds_of_eventually_eq ?_⟩
  filter_upwards [self_mem_nhdsWithin,hj] with s hs he
  simp only [stair,if_pos (lt_of_lt_of_le hs t.property.2),he]

def jumpChart (T : ℝ) (x y : E) (z : Fin m → E) (u : Fin m → ℝ) : DPath T E where
  val := stair T x y z u
  right := stair_right _ _ _ _ _
  left := stair_left _ _ _ _ _
  bounded := by
    have hs := ((Set.finite_range (fun s : Finset (Fin m) => x + ∑ i ∈ s, z i)).insert y).isBounded
    apply hs.subset
    rintro _ ⟨t,rfl⟩
    unfold stair
    split
    · exact .inr ⟨_,congrArg (x + ·) (sum_filter (fun i => u i ≤ (t:ℝ)) z)⟩
    exact .inl rfl

theorem jumpChart_cont (x y : E) (z : Fin m → E) (hd : 0 < d) :
    ContinuousOn (jumpChart T x y z) (knots T d m) := by
  intro u hu
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hc := (moveCost_cont u).continuousAt (x := u)
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hc _ (lt_min hd hε)
  refine ⟨δ,hδ,fun v _ hv => ?_⟩
  have h := hh hv
  have hn : 0 ≤ moveCost u v := sum_nonneg fun _ _ => abs_nonneg _
  rw [moveCost_self,Real.dist_eq,sub_zero,abs_of_nonneg hn,lt_min_iff] at h
  obtain ⟨e,he,hs⟩ := knot_slide hd hu h.1
  rw [dist_comm]
  refine lt_of_le_of_lt (DPath.Match.bound ⟨hn,e,fun t => ⟨he t,?_⟩⟩) h.2
  have ht : (t:ℝ) < T ↔ (e t:ℝ) < T := by
    rw [← not_le,← not_le]
    apply not_congr
    constructor
    · intro h
      rwa [DPath.last_fixed e (le_antisymm t.property.2 h)]
    intro h
    have ht' := DPath.last_fixed e.symm (le_antisymm (e t).property.2 h)
    rw [OrderIso.symm_apply_apply] at ht'
    rwa [← ht'] at h
  change dist (stair T x y z u t) (stair T x y z v (e t)) ≤ moveCost u v
  simpa only [stair,ht,hs,dist_self] using hn

theorem jumpChart_compact (T : ℝ) (x y : E) (z : Fin m → E) (hd : 0 < d) :
    IsCompact (jumpChart T x y z '' knots T d m) :=
  (knots_compact _ _ _).image_of_continuousOn (jumpChart_cont x y z hd)

end Kawasaki
