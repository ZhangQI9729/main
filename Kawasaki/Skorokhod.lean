import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! The Skorokhod J₁ distance on the compact time window. We use the
uniform displacement of time, not the equivalent complete metric.
Every order automorphism of the interval is a homeomorphism. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
abbrev Window (T : ℝ) := Set.Icc (0:ℝ) T

structure DPath (T : ℝ) (E : Type) [MetricSpace E] where
  val : Window T → E
  right : ∀ t, ContinuousWithinAt val (Ici t) t
  left : ∀ t, ∃ x, Tendsto val (𝓝[<] t) (𝓝 x)
  bounded : Bornology.IsBounded (range val)

namespace DPath
variable {T : ℝ} {E : Type} [MetricSpace E]
instance : CoeFun (DPath T E) (fun _ => Window T → E) := ⟨val⟩

@[ext] theorem ext {f g : DPath T E} (he : ∀ t, f t = g t) : f = g := by
  cases f; cases g; congr 1; exact funext he

def Match (f g : DPath T E) (r : ℝ) :=
  0 ≤ r ∧ ∃ e : Window T ≃o Window T, ∀ t, dist t (e t) ≤ r ∧ dist (f t) (g (e t)) ≤ r

def jDist (f g : DPath T E) := sInf {r | Match f g r}

variable {f g k : DPath T E} {r s : ℝ}

theorem uniform_match (hr : 0 ≤ r) (h : ∀ t, dist (f t) (g t) ≤ r) : Match f g r :=
  ⟨hr,OrderIso.refl _,fun t => ⟨by change dist t t ≤ r; rwa [dist_self],h t⟩⟩

theorem some_match (f g : DPath T E) : ∃ r, Match f g r := by
  have hb := f.bounded.union g.bounded
  obtain ⟨r,hr⟩ := Metric.isBounded_iff.mp hb
  exact ⟨max 0 r,uniform_match (le_max_left _ _) fun t =>
    (hr (.inl (mem_range_self t)) (.inr (mem_range_self t))).trans (le_max_right _ _)⟩

theorem Match.symm (h : Match f g r) : Match g f r := by
  obtain ⟨hr,e,he⟩ := h
  refine ⟨hr,e.symm,fun t => ?_⟩
  simpa only [OrderIso.apply_symm_apply,dist_comm (e.symm t),dist_comm (f (e.symm t))]
    using he (e.symm t)

theorem Match.trans (h : Match f g r) (h' : Match g k s) : Match f k (r+s) := by
  obtain ⟨hr,e,he⟩ := h
  obtain ⟨hs,d,hd⟩ := h'
  refine ⟨add_nonneg hr hs,e.trans d,fun t => ⟨?_,?_⟩⟩
  · exact (dist_triangle t (e t) (d (e t))).trans (add_le_add (he t).1 (hd (e t)).1)
  exact (dist_triangle _ (g (e t)) _).trans (add_le_add (he t).2 (hd (e t)).2)

theorem Match.bound (h : Match f g r) : jDist f g ≤ r :=
  csInf_le ⟨0,fun _ hm => hm.1⟩ h

theorem jDist_nonneg (f g : DPath T E) : 0 ≤ jDist f g :=
  le_csInf (some_match f g) fun _ hr => hr.1

theorem match_lt (h : jDist f g < r) :
    ∃ e : Window T ≃o Window T, ∀ t, dist t (e t) < r ∧ dist (f t) (g (e t)) < r := by
  obtain ⟨s,⟨_,e,he⟩,hs⟩ := exists_lt_of_csInf_lt (some_match f g) h
  exact ⟨e,fun t => ⟨(he t).1.trans_lt hs,(he t).2.trans_lt hs⟩⟩

theorem jDist_comm (f g : DPath T E) : jDist f g = jDist g f := by
  have he (f g : DPath T E) : jDist f g ≤ jDist g f :=
    le_csInf (some_match g f) fun _ h => Match.bound (Match.symm h)
  exact le_antisymm (he f g) (he g f)

theorem jDist_triangle (f g k : DPath T E) : jDist f k ≤ jDist f g + jDist g k := by
  apply sub_le_iff_le_add'.mp
  apply le_csInf (some_match g k)
  intro s hs
  rw [sub_le_comm]
  exact le_csInf (some_match f g) fun r hr =>
    sub_le_iff_le_add.mpr (Match.bound (Match.trans hr hs))

end DPath
end Kawasaki
