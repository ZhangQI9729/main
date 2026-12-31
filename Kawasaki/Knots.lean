import Kawasaki.TimeChange

/-! Compact sets of ordered interior jump times with a common
lower bound on all spacings, including both endpoints. -/
open Filter Set Finset
open scoped Topology
noncomputable section
namespace Kawasaki
variable {T d : ℝ} {m : ℕ}

def knots (T d : ℝ) (m : ℕ) : Set (Fin m → ℝ) :=
  {u | (∀ i, u i ∈ Set.Icc d (T-d)) ∧ ∀ i j, i < j → u i + d ≤ u j}

theorem knots_compact (T d : ℝ) (m : ℕ) : IsCompact (knots T d m) := by
  have he : knots T d m = (Set.pi Set.univ fun _ => Set.Icc d (T-d)) ∩
      (⋂ i : Fin m, ⋂ j : Fin m, ⋂ _ : i < j, {u | u i + d ≤ u j}) := by
    ext u
    simp only [knots,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_pi,Set.mem_univ,forall_const]
  rw [he]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply i).add continuous_const) (continuous_apply j))

theorem knot_slide {u : Fin m → ℝ} (hd : 0 < d) (hu : u ∈ knots T d m)
    {v : Fin m → ℝ} (hc : moveCost u v < d) :
    ∃ e : Window T ≃o Window T, (∀ t, dist t (e t) ≤ moveCost u v) ∧
      ∀ i, ∀ t : Window T, u i ≤ t ↔ v i ≤ (e t : ℝ) := by
  let f (t : ℝ) := t + shiftTime d u v t
  have hf : Continuous f := continuous_id.add (continuous_finset_sum _ fun i _ =>
    continuous_const.mul (((continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const d))).max
      continuous_const))
  have hz (t : ℝ) (he : ∀ i, d ≤ |t-u i|) : f t = t := by
    have hh : shiftTime d u v t = 0 := sum_eq_zero fun i _ => by rw [tent_zero hd (he i),mul_zero]
    rw [show f t = t + shiftTime d u v t from rfl,hh,add_zero]
  have h0 : f 0 = 0 := hz 0 fun i => by
    rw [zero_sub,abs_neg]; exact (hu.1 i).1.trans (le_abs_self _)
  have ht : f T = T := hz T fun i => (show d ≤ T-u i by linarith [(hu.1 i).2]).trans (le_abs_self _)
  obtain ⟨e,he⟩ := interval_iso (shifted_mono hd hc) hf h0 ht
  refine ⟨e,fun t => ?_,fun i t => ?_⟩
  · rw [Subtype.dist_eq,Real.dist_eq,he,abs_sub_comm,add_sub_cancel_left]
    exact shift_bound hd _ _ _
  have hi : u i ∈ Window T := ⟨hd.le.trans (hu.1 i).1,(hu.1 i).2.trans (sub_le_self _ hd.le)⟩
  let p : Window T := ⟨u i,hi⟩
  have hh : (e p:ℝ) = v i := by
    rw [he]
    change u i + shiftTime d u v (u i) = _
    rw [shiftTime,sum_eq_single i]
    · simp [tent]
    · intro j _ hj
      have hj' : d ≤ |u i-u j| := by
        rcases lt_or_gt_of_ne hj with h|h
        · exact le_trans (by linarith [hu.2 _ _ h]) (le_abs_self _)
        rw [abs_sub_comm]
        exact le_trans (by linarith [hu.2 _ _ h]) (le_abs_self _)
      rw [tent_zero hd hj',mul_zero]
    · simp
  rw [← hh]
  change p ≤ t ↔ e p ≤ e t
  exact e.le_iff_le.symm

end Kawasaki
