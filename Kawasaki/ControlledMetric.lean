import Kawasaki.Distortion

/-! A second distance with a penalty for time distortion. It dominates the uniform-displacement J₁ distance. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T r s : ℝ} {E : Type} [MetricSpace E]

def Aligned (f g : DPath T E) (r : ℝ) :=
  ∃ e : Window T ≃o Window T, Control e r ∧ ∀ t, dist (f t) (g (e t)) ≤ r

def strongDist (f g : DPath T E) := sInf {r | Aligned f g r}

variable {f g k : DPath T E}

theorem Aligned.bound (h : Aligned f g r) : strongDist f g ≤ r :=
  csInf_le ⟨0,fun _ a => a.choose_spec.1.nonneg⟩ h

theorem Aligned.j1 (h : Aligned f g r) : dist f g ≤ r := by
  obtain ⟨e,hc,he⟩ := h
  exact Match.bound ⟨hc.nonneg,e,fun t => ⟨hc.move t,he t⟩⟩

theorem aligned_exists (f g : DPath T E) : ∃ r, Aligned f g r := by
  obtain ⟨r,hr⟩ := Metric.isBounded_iff.mp (f.bounded.union g.bounded)
  exact ⟨max 0 r,_,(Control.id T).mono (le_max_left _ _),fun t =>
    (hr (.inl (mem_range_self t)) (.inr (mem_range_self t))).trans (le_max_right _ _)⟩

theorem dist_le_strongDist (f g : DPath T E) : dist f g ≤ strongDist f g :=
  le_csInf (aligned_exists f g) fun _ h => Aligned.j1 h

theorem Aligned.symm (h : Aligned f g r) : Aligned g f r := by
  obtain ⟨e,hc,he⟩ := h
  refine ⟨_,hc.symm,fun t => ?_⟩
  simpa only [OrderIso.apply_symm_apply,dist_comm (f (e.symm t))] using he (e.symm t)

theorem Aligned.trans (h : Aligned f g r) (h' : Aligned g k s) : Aligned f k (r+s) := by
  obtain ⟨e,hc,he⟩ := h
  obtain ⟨d,hd,hg⟩ := h'
  exact ⟨_,hc.trans hd,fun t => (dist_triangle _ (g (e t)) _).trans (add_le_add (he t) (hg _))⟩

theorem aligned_of_lt (h : strongDist f g < r) : Aligned f g r := by
  obtain ⟨s,⟨e,hc,he⟩,hs⟩ := exists_lt_of_csInf_lt (aligned_exists f g) h
  exact ⟨e,hc.mono hs.le,fun t => (he t).trans hs.le⟩

def controlledMetric (T : ℝ) (E : Type) [MetricSpace E] : MetricSpace (DPath T E) where
  dist := strongDist
  dist_self f := le_antisymm (Aligned.bound ⟨_,Control.id T,fun t => (dist_self (f t)).le⟩)
    (dist_nonneg.trans (dist_le_strongDist _ _))
  dist_comm f g := by
    have h (x y : DPath T E) : strongDist x y ≤ strongDist y x :=
      le_csInf (aligned_exists y x) fun _ h => Aligned.bound (Aligned.symm h)
    exact le_antisymm (h _ _) (h _ _)
  dist_triangle f g k := by
    apply sub_le_iff_le_add'.mp
    apply le_csInf (aligned_exists g k)
    intro s hs
    rw [sub_le_comm]
    exact le_csInf (aligned_exists f g) fun _ hr =>
      sub_le_iff_le_add.mpr (Aligned.bound (Aligned.trans hr hs))
  eq_of_dist_eq_zero h :=
    dist_le_zero.mp ((dist_le_strongDist _ _).trans_eq h)

end Kawasaki.DPath

