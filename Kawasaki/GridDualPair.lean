import Kawasaki.Neighbours

/-! Bilinear grid pairing and the adjacent-block identity. -/
open Finset Real
noncomputable section
namespace Kawasaki

variable {N : ℕ}

def gridL1 (f : Grid N → ℂ) := mesh N^2 * ∑ x, ‖f x‖

def gridDual (f z : Grid N → ℂ) := dft (f*z) 0

theorem gridL1_nonneg (f : Grid N → ℂ) : 0 ≤ gridL1 f := by unfold gridL1; positivity

theorem gridDual_eq (f z : Grid N → ℂ) :
    gridDual f z = (mesh N : ℂ)^2 * ∑ x, f x * z x := by
  have he : (Fintype.card (Grid N) : ℂ) = ((mesh N:ℂ)^2)⁻¹ := by
    exact_mod_cast congrArg Complex.ofReal (mesh_card N)
  simp only [gridDual,dft,rawFT,he,mode_zero_left,map_one,mul_one,Pi.mul_apply,div_inv_eq_mul]
  rw [mul_comm]

theorem gridDual_real (f z : Grid N → ℝ) :
    gridDual (fun x => (f x:ℂ)) (fun x => (z x:ℂ)) = gridPair (mesh N) f z := by
  rw [gridDual_eq,gridPair]
  push_cast
  rfl

theorem gridDual_le (f z : Grid N → ℂ) : ‖gridDual f z‖ ≤ gridL1 f * ‖z‖ := by
  rw [gridDual_eq, norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,gridL1,
    mul_assoc, sum_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (norm_sum_le _ _).trans (sum_le_sum fun x _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _))

theorem gridDual_dft (f z : Grid N → ℂ) :
    gridDual f z = ∑ k, dft f k * dft z (-k) := by
  simpa only [zero_sub] using dft_product f z 0

theorem gridDual_blocks (ρ : Plane → ℝ) (f z : Grid N → ℂ) :
    gridDual f z = ∑ j ∈ gridLevels N, gridDual (gridBlock ρ j f) z := by
  simp only [gridDual_dft,gridBlock,gridOp_dft]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by
    rw [← sum_mul,← sum_mul,← Complex.ofReal_sum,gridBand_sum,Complex.ofReal_one,one_mul]

variable {ρ : Plane → ℝ} {j : ℕ}

theorem Cutoff.grid_pair_neighbours (h : Cutoff ρ) (hj : j ∈ gridLevels N)
    (f z : Grid N → ℂ) :
    gridDual (gridBlock ρ j f) z =
      ∑ i ∈ gridLevels N ∩ neighbours j, gridDual (gridBlock ρ j f) (gridBlock ρ i z) := by
  simp only [gridDual_dft,gridBlock,gridOp_dft,centered_neg]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : gridBand ρ N j (centered k) = 0
  · simp [hk]
  rw [← mul_sum,← sum_mul,← Complex.ofReal_sum,h.gridBand_neighbours hj hk,
    Complex.ofReal_one, one_mul]

theorem gridBlock_norm_le (ρ : Plane → ℝ) (a : ℝ) (hj : j ∈ gridLevels N)
    (f : Grid N → ℂ) : ‖gridBlock ρ j f‖ ≤ dyadicWeight (-a) j * gridNorm ρ a f := by
  rw [weight_neg, le_inv_mul_iff₀ (weight_pos _ _)]
  exact gridNorm_bound _ _ _ hj

theorem Cutoff.grid_pair_block (h : Cutoff ρ) (a : ℝ) (hj : j ∈ gridLevels N)
    (f z : Grid N → ℂ) :
    ‖gridDual (gridBlock ρ j f) z‖ ≤
      3 * 64^|a| * gridNorm ρ (-a) z * (dyadicWeight a j * gridL1 (gridBlock ρ j f)) := by
  have hn := gridNorm_nonneg ρ (-a) z
  have hh := gridL1_nonneg (gridBlock ρ j f)
  rw [h.grid_pair_neighbours hj]
  apply (norm_sum_le _ _).trans
  have ht (i : ℕ) (hi : i ∈ gridLevels N ∩ neighbours j) :
      ‖gridDual (gridBlock ρ j f) (gridBlock ρ i z)‖ ≤
      64^|a| * gridNorm ρ (-a) z * (dyadicWeight a j * gridL1 (gridBlock ρ j f)) := by
    obtain ⟨hi,he⟩ := mem_inter.mp hi
    obtain ⟨ha,hb⟩ := mem_neighbours.mp he
    have hl := gridBlock_norm_le ρ (-a) hi z
    rw [neg_neg] at hl
    apply (gridDual_le _ _).trans
    apply (mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_right
      (nearby_weight a (by omega : i ≤ j+6) (by omega)) hn)) hh).trans
    exact le_of_eq (by ring)
  apply (sum_le_sum ht).trans
  rw [sum_const,nsmul_eq_mul,mul_assoc 3,mul_assoc 3]
  have hc : (gridLevels N ∩ neighbours j).card ≤ 3 :=
    (card_le_card inter_subset_right).trans (card_neighbours j)
  have := weight_pos a j
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end Kawasaki
