import Kawasaki.Skorokhod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Separation of the J₁ distance uses right continuity on the
half-open interval and the fixed terminal point of the time change. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T r : ℝ} {E : Type} [MetricSpace E]

theorem last_fixed (e : Window T ≃o Window T) {t : Window T} (ht : (t:ℝ) = T) :
    e t = t := by
  have h (s : Window T) : s ≤ t := show (s:ℝ) ≤ t by rw [ht]; exact s.property.2
  apply le_antisymm (h _)
  exact (e.symm_apply_le).mp (h _)

theorem probe (t : Window T) (hr : 0 < r) :
    ∃ u : Window T, ∃ δ : ℝ, 0 < δ ∧ t ≤ u ∧ dist u t < r ∧
      ∀ e : Window T ≃o Window T, dist u (e u) < δ → t ≤ e u ∧ dist (e u) t < r := by
  rcases t.property.2.eq_or_lt with ht|ht
  · refine ⟨t,r,hr,le_rfl,by rwa [dist_self],fun e _ => ?_⟩
    rw [last_fixed e ht,dist_self]
    exact ⟨le_rfl,hr⟩
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min ht (lt_add_of_pos_right (t:ℝ) hr))
  let u : Window T := ⟨v,t.property.1.trans hv.le,(lt_min_iff.mp hv').1.le⟩
  have htu : t ≤ u := hv.le
  have hu : dist u t < r := by
    rw [Subtype.dist_eq,Real.dist_eq,abs_lt]
    change -r < v-t ∧ v-t < r
    constructor <;> linarith [(lt_min_iff.mp hv').2]
  refine ⟨u,min (v-t) (r-dist u t),lt_min (sub_pos.mpr hv) (sub_pos.mpr hu),htu,hu,
    fun e he => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp he
  constructor
  · rw [Subtype.dist_eq,Real.dist_eq,abs_lt] at h1
    change (t:ℝ) ≤ e u
    change -_ < v-(e u:ℝ) ∧ v-(e u:ℝ) < _ at h1
    linarith
  exact (dist_triangle (e u) u t).trans_lt (by rw [dist_comm (e u)]; linarith)

theorem jDist_zero {f g : DPath T E} (h : jDist f g = 0) : f = g := by
  apply ext
  intro t
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  by_contra! hlt
  let d := dist (f t) (g t) / 3
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨r,hr,hf⟩ := Metric.continuousWithinAt_iff.mp (f.right t) d hd
  obtain ⟨s,hs,hg⟩ := Metric.continuousWithinAt_iff.mp (g.right t) d hd
  obtain ⟨u,δ,hδ,htu,hu,he⟩ := probe t (lt_min hr hs)
  obtain ⟨e,hε⟩ := match_lt (show jDist f g < min δ d by rw [h]; exact lt_min hδ hd)
  obtain ⟨ht',hu'⟩ := he e (lt_min_iff.mp (hε u).1).1
  have h1 := hf htu (lt_min_iff.mp hu).1
  have h2 := hg ht' (lt_min_iff.mp hu').2
  have h3 := (lt_min_iff.mp (hε u).2).2
  rw [dist_comm] at h1
  unfold d at h1 h2 h3
  linarith [dist_triangle (f t) (f u) (g t),dist_triangle (f u) (g (e u)) (g t)]

instance : MetricSpace (DPath T E) where
  dist := jDist
  dist_self f := le_antisymm (uniform_match le_rfl (fun t => (dist_self (f t)).le)).bound
    (jDist_nonneg _ _)
  dist_comm := jDist_comm
  dist_triangle := jDist_triangle
  eq_of_dist_eq_zero := jDist_zero

instance : MeasurableSpace (DPath T E) := borel _
instance : BorelSpace (DPath T E) := ⟨rfl⟩

theorem dist_le_uniform {f g : DPath T E} (hr : 0 ≤ r)
    (hu : ∀ t, dist (f t) (g t) ≤ r) : dist f g ≤ r := (uniform_match hr hu).bound

end Kawasaki.DPath
