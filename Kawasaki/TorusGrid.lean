import Kawasaki.Torus
import Mathlib.Analysis.Normed.Group.AddCircle

/-! Geometry of the unit torus with its max metric, and its odd sampling grids. -/
open UnitAddTorus Finset Real
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki
variable {N : ℕ}

theorem circle_int (n : ℤ) : ((n:ℝ) : UnitAddCircle) = 0 := by
  have he : (n:ℝ) = n • (1:ℝ) := by simp
  rw [he, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]

theorem circle_mesh {i j : ℤ} (h : (i : ZMod (2*N+1)) = (j : ZMod (2*N+1))) :
    ((mesh N * i : ℝ) : UnitAddCircle) = ((mesh N * j : ℝ) : UnitAddCircle) := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have hh : mesh N * j - mesh N * i = k := by
    rw [← mul_sub, ← Int.cast_sub, hk, mesh]
    push_cast; field_simp
  exact (sub_eq_zero.mp (by rw [← AddCircle.coe_sub, hh, circle_int] :
    ((mesh N*j:ℝ):UnitAddCircle) - ((mesh N*i:ℝ):UnitAddCircle) = 0)).symm

theorem gridPoint_index (N : ℕ) (z : Frequency) (i : Fin 2) :
    gridPoint (index N z) i = ((mesh N * (coord z i:ℝ) : ℝ) : UnitAddCircle) := by
  apply circle_mesh (N := N)
  unfold coord centered index
  split <;> simp [ZMod.coe_valMinAbs]

@[simp] theorem gridPoint_zero : gridPoint (0 : Grid N) = 0 := by
  ext i; simp [gridPoint, coord]

theorem gridPoint_add (x y : Grid N) : gridPoint (x+y) = gridPoint x + gridPoint y := by
  conv => lhs; rw [← centered_cast x, ← centered_cast y, ← index_add]
  ext i
  rw [gridPoint_index]
  simp only [Pi.add_apply, gridPoint, coord, Prod.fst_add, Prod.snd_add]
  split <;> simp only [Int.cast_add, mul_add, AddCircle.coe_add]

@[simp] theorem gridPoint_neg (x : Grid N) : gridPoint (-x) = -gridPoint x :=
  eq_neg_of_add_eq_zero_left (by rw [← gridPoint_add, neg_add_cancel, gridPoint_zero])

theorem gridPoint_sub (x y : Grid N) : gridPoint (x-y) = gridPoint x - gridPoint y := by
  simp [sub_eq_add_neg, gridPoint_add]

theorem gridPoint_coord (x : Grid N) (i : Fin 2) :
    ‖gridPoint x i‖ = mesh N * |(coord (centered x) i:ℝ)| := by
  rw [gridPoint, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr]
  · rw [abs_mul, abs_of_pos (mesh_pos _)]
  rw [abs_mul, abs_of_pos (mesh_pos _), abs_one]
  exact axis_half (centered_mem x) i

theorem gridPoint_len (x : Grid N) :
    mesh N / 2 * freqLen (centered x) ≤ ‖gridPoint x‖ := by
  obtain ⟨i,hi⟩ := large_axis (centered x)
  apply le_trans _ (norm_le_pi_norm (gridPoint x) i)
  rw [gridPoint_coord]
  linarith [mul_le_mul_of_nonneg_left hi (mesh_pos N).le]

theorem nearest_circle (N : ℕ) (x : UnitAddCircle) :
    ∃ i : ℤ, ‖x - ((mesh N * i : ℝ):UnitAddCircle)‖ ≤ mesh N / 2 := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
  let i := round (t/mesh N)
  have ht : |t-mesh N*i| ≤ mesh N/2 := by
    have he := mesh_pos N
    rw [show t-mesh N*i = mesh N*(t/mesh N-i) by field_simp, abs_mul, abs_of_pos he]
    linarith [mul_le_mul_of_nonneg_left (abs_sub_round (t/mesh N)) he.le]
  refine ⟨i,?_⟩
  change ‖(t:UnitAddCircle) - ((mesh N * i : ℝ):UnitAddCircle)‖ ≤ _
  rw [← AddCircle.coe_sub, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr]
  · exact ht
  rw [abs_one]; linarith [mesh_le_one N]

theorem nearest_grid (N : ℕ) (v : Torus) :
    ∃ x : Grid N, ‖v-gridPoint x‖ ≤ mesh N/2 := by
  obtain ⟨i,hi⟩ := nearest_circle N (v 0)
  obtain ⟨j,hj⟩ := nearest_circle N (v 1)
  refine ⟨index N (i,j), (pi_norm_le_iff_of_nonneg (half_pos (mesh_pos N)).le).mpr ?_⟩
  intro k
  rw [Pi.sub_apply, gridPoint_index]
  fin_cases k
  · exact hi
  · exact hj

end Kawasaki
