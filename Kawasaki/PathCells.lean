import Kawasaki.PathSlide

/-! A finite partition represented by the interior cuts and a terminal flag. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T r s : ℝ} {E : Type} [MetricSpace E]
variable {ι : Type} [Fintype ι] {u v : ι → Window T} {d : ℝ}

def cell (u : ι → Window T) (t : Window T) := ({i | u i ≤ t},decide ((t:ℝ) = T))

theorem final_iff (e : Window T ≃o Window T) (t : Window T) :
    ((e t : ℝ) = T) ↔ ((t:ℝ) = T) := by
  constructor
  · intro h
    have hh := last_fixed e.symm h
    rw [e.symm_apply_apply] at hh
    exact (congrArg Subtype.val hh).trans h
  intro h
  rw [last_fixed e h,h]

omit [Fintype ι] in
theorem cell_move {e : Window T ≃o Window T} (h : ∀ i, e (u i) = v i) (t : Window T) :
    cell v (e t) = cell u t := by
  simp only [cell,← h,OrderIso.le_iff_le,final_iff]

theorem finite_cells (f : DPath T E) (hr : 0 < r) :
    ∃ (n : ℕ) (u : Fin n → Window T), Interior u ∧
      ∀ x y, cell u x = cell u y → dist (f x) (f y) < r := by
  obtain ⟨S,hS⟩ := finite_marks f.right f.left hr
  let U := S.filter (fun c : Window T => (c:ℝ) ∈ Ioo 0 T)
  let e := (Fintype.equivFin U).symm
  let u := fun i => (e i).val
  refine ⟨_,u,⟨Subtype.val_injective.comp e.injective,fun i =>
    (Finset.mem_filter.mp (e i).property).2⟩,?_⟩
  intro x y he
  have ht : ((x:ℝ) = T) ↔ ((y:ℝ) = T) := by
    simpa only [cell,decide_eq_decide] using congrArg Prod.snd he
  apply hS
  intro c hc
  rcases c.property.1.eq_or_lt with h0|h0
  · exact iff_of_true (show (c:ℝ) ≤ x from h0.ge.trans x.property.1)
      (show (c:ℝ) ≤ y from h0.ge.trans y.property.1)
  rcases c.property.2.eq_or_lt with hT|hT
  · have hx (t : Window T) : c ≤ t ↔ (t:ℝ) = T := by
      change (c:ℝ) ≤ t ↔ _
      rw [hT]
      exact ⟨fun h => le_antisymm t.property.2 h,fun h => h.ge⟩
    rwa [hx,hx]
  let z : U := ⟨c,Finset.mem_filter.mpr ⟨hc,h0,hT⟩⟩
  have hp : u (e.symm z) ≤ x ↔ u (e.symm z) ≤ y :=
    Set.ext_iff.mp (congrArg Prod.fst he) (e.symm z)
  simpa only [u,Equiv.apply_symm_apply,z] using hp

end Kawasaki.DPath

