import Kawasaki.TimeGridPairs

/-! Floor projections, their error, the relation of successive levels, and nearby points. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.TimeGrid
variable {T : ℝ} {K j n i p : ℕ} {E : Type} [NormedAddCommGroup E]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Window T → Ω → E}
  {hT : 0 < T} {A B : ℝ}

def left (hT : 0 < T) (j : ℕ) (t : Window T) := atIndex hT (count 1 j) (index (count 1 j) t)

theorem left_error (hT : 0 < T) (j : ℕ) (t : Window T) :
    (left hT j t).val ≤ t.val ∧ t.val-(left hT j t).val ≤ T/count 1 j := by
  rw [left,atIndex_val hT (count_pos Nat.one_pos _) (index_le hT _ t)]
  have ht := t.property.1
  have hN : 0 < (count 1 j:ℝ) := by exact_mod_cast count_pos Nat.one_pos j
  have hl := Nat.floor_le (by positivity : 0 ≤ t.val/T*(count 1 j))
  have hu := Nat.lt_floor_add_one (t.val/T*(count 1 j))
  unfold index
  constructor <;> field_simp at hl hu ⊢ <;> linarith

theorem adjacent (hT : 0 < T) (hi : i < n) :
    (atIndex hT n i).val ≤ (atIndex hT n (i+1)).val ∧
    (atIndex hT n (i+1)).val - (atIndex hT n i).val ≤ T/n := by
  have hn : 0 < n := by omega
  rw [atIndex_val hT hn hi.le,atIndex_val hT hn hi]
  push_cast
  constructor
  · gcongr; linarith
  exact le_of_eq (by ring)

theorem index_near (hT : 0 < T) (hn : 0 < n) {v t : Window T} (h : dist t v < T/n) :
    index n t ≤ index n v + 1 := by
  rw [Subtype.dist_eq,Real.dist_eq] at h
  have hu := Nat.lt_floor_add_one (v.val/T*n)
  unfold index
  apply Nat.lt_succ_iff.mp
  have ht := t.property.1
  apply (Nat.floor_lt (by positivity : 0 ≤ t.val/T*n)).mpr
  push_cast
  have he := (le_abs_self _).trans_lt h
  field_simp at hu he ⊢
  linarith

theorem neighbor (hT : 0 < T) (hn : 0 < n) (x : Window T → E)
    (hB : 0 ≤ B) (hx : ∀ i, i < n → dist (x (atIndex hT n i)) (x (atIndex hT n (i+1))) ≤ B)
    {v t : Window T} (h : dist t v < T/n) :
    dist (x (atIndex hT n (index n t))) (x (atIndex hT n (index n v))) ≤ B := by
  have h₁ := index_near hT hn h
  have h₂ := index_near hT hn (show dist v t < T/n by rwa [dist_comm])
  have ht := index_le hT n t
  have hv := index_le hT n v
  rcases (by omega : index n v = index n t ∨
    index n v = index n t + 1 ∨ index n t = index n v + 1) with he|he|he
  · rwa [he,dist_self]
  · rw [he]
    exact hx _ (by omega)
  · rw [he,dist_comm]
    exact hx _ (by omega)

end Kawasaki.TimeGrid

