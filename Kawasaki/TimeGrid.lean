import Kawasaki.HighWindow

/-! Nested uniform grids with sixteen subdivisions. At every level a fine point has an explicit coarse predecessor. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.TimeGrid
variable {T : ℝ} {K j n i p : ℕ} {E : Type} [NormedAddCommGroup E]

def count (K j : ℕ) := K*16^j
def atIndex (hT : 0 < T) (n i : ℕ) := DPath.point hT.le (i*T/n)
def index (n : ℕ) (t : Window T) := ⌊(t.val/T)*n⌋₊

theorem count_pos (hK : 0 < K) (j : ℕ) : 0 < count K j := by unfold count; positivity
theorem succ (K j : ℕ) : count K (j+1) = count K j * 16 := by simp [count,pow_succ,mul_assoc]
theorem atIndex_val (hT : 0 < T) (hn : 0 < n) (hi : i ≤ n) :
    (atIndex hT n i).val = i*T/n := by
  change min (max 0 _) T = _
  rw [max_eq_right (by positivity : 0 ≤ i*T/n)]
  exact min_eq_left ((div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr (by
    rw [mul_comm T]
    gcongr))

theorem index_le (hT : 0 < T) (n : ℕ) (t : Window T) : index n t ≤ n := by
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_left (by positivity) ((div_le_one hT).mpr t.property.2)

theorem step (hT : 0 < T) (hn : 0 < n) (hi : i ≤ n*16) :
    (atIndex hT n (i/16)).val ≤ (atIndex hT (n*16) i).val ∧
    (atIndex hT (n*16) i).val - (atIndex hT n (i/16)).val ≤ T/n := by
  rw [atIndex_val hT hn (show i/16 ≤ n by omega),atIndex_val hT (by positivity) hi]
  have he₁ : (↑(i/16 : ℕ) : ℝ)*16 ≤ i := by exact_mod_cast (by omega : i/16*16 ≤ i)
  have he₂ : (i:ℝ) ≤ (↑(i/16 : ℕ)+1)*16 :=
    by exact_mod_cast (by omega : i ≤ (i/16+1)*16)
  push_cast
  constructor
  · field_simp
    nlinarith
  field_simp
  nlinarith

theorem index_succ (K j : ℕ) (t : Window T) :
    index (count K (j+1)) t / 16 = index (count K j) t := by
  unfold index
  rw [succ,Nat.cast_mul,← mul_assoc,Nat.mul_cast_floor_div_cancel (by decide : 16 ≠ 0)]

theorem approx (hT : 0 < T) (hK : 0 < K) (t : Window T) :
    Tendsto (fun j => atIndex hT (count K j) (index (count K j) t)) atTop (𝓝 t) := by
  have hn : Tendsto (fun j => (count K j:ℝ)) atTop atTop := by
    simp only [count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 16)).const_mul_atTop
      (by positivity)
  apply tendsto_subtype_rng.mpr
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
    (tendsto_const_nhds.div_atTop (a := T) hn)
  rw [atIndex_val hT (count_pos hK _) (index_le hT _ t),Real.dist_eq]
  have ht := t.property.1
  have hN : 0 < (count K j:ℝ) := by exact_mod_cast count_pos hK j
  have hl := Nat.floor_le (by positivity : 0 ≤ t.val/T*(count K j))
  have hu := Nat.lt_floor_add_one (t.val/T*(count K j))
  unfold index
  rw [abs_of_nonpos]
  · field_simp at hu ⊢
    linarith
  field_simp at hl ⊢
  linarith

end Kawasaki.TimeGrid

