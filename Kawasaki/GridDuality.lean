import Kawasaki.GridModulus

/-! §2, e:dualgrid. The geometric sum is finite for every a < θ. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {a θ : ℝ}

theorem Cutoff.gridBlock_L1 (h : Cutoff ρ) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N → ∀ j ∈ gridLevels N, ∀ f : Grid N → ℂ,
      dyadicWeight θ j * gridL1 (gridBlock ρ j f) ≤
        C*(gridL1 f + gridModulus θ f) := by
  obtain ⟨A,hA,ha⟩ := h.block_moment (θ := 0) le_rfl
  obtain ⟨B,hB,hb⟩ := h.block_moment hθ.le
  refine ⟨A+B,by positivity,fun N hN j hj f => ?_⟩
  have hf := gridL1_nonneg f
  have hg := gridModulus_nonneg θ f
  by_cases hz : j = 0
  · subst j
    have he := (ha N hN).2 0 hj
    rw [dyadicWeight,pow_zero,one_mul,stencil_mass] at he
    rw [dyadicWeight,pow_zero,one_mul,gridBlock,gridOp_conv]
    apply (gridL1_conv _ _).trans
    exact mul_le_mul (he.trans (by linarith)) (le_add_of_nonneg_right hg) hf (by positivity)
  have ht := gridL1_cancel (h.grid_zero N (by omega : 1 ≤ j)) θ f
  apply (mul_le_mul_of_nonneg_left ht (weight_pos _ _).le).trans
  rw [← mul_assoc]
  exact mul_le_mul (((hb N hN).2 j hj).trans (by linarith))
    (le_add_of_nonneg_left hf) hg (by positivity)

theorem Cutoff.grid_duality (h : Cutoff ρ) (hθ : 0 < θ) (ha : a < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N → ∀ f z : Grid N → ℂ,
      ‖gridDual f z‖ ≤ C * gridNorm ρ (-a) z * (gridL1 f + gridModulus θ f) := by
  obtain ⟨A,hA,hb⟩ := h.gridBlock_L1 hθ
  have hs := weight_summable (sub_neg.mpr ha)
  let D := ∑' j, dyadicWeight (a-θ) j
  have hD : 0 < D := (weight_pos (a-θ) 0).trans_le
    (hs.le_tsum 0 (fun _ _ => (weight_pos _ _).le))
  refine ⟨3*64^|a| * A * D, by positivity,fun N hN f z => ?_⟩
  let Z := gridNorm ρ (-a) z
  let M := gridL1 f + gridModulus θ f
  have hZ : 0 ≤ Z := gridNorm_nonneg _ _ _
  have hM : 0 ≤ M := add_nonneg (gridL1_nonneg _) (gridModulus_nonneg _ _)
  let L := 3*64^|a| * Z * (A*M)
  have hL : 0 ≤ L := by unfold L; positivity
  have he (j : ℕ) (hj : j ∈ gridLevels N) :
      ‖gridDual (gridBlock ρ j f) z‖ ≤ dyadicWeight (a-θ) j * L := by
    apply (h.grid_pair_block a hj _ _).trans
    have ht : dyadicWeight a j = dyadicWeight (a-θ) j * dyadicWeight θ j := by
      rw [← weight_add,sub_add_cancel]
    rw [ht,mul_assoc (dyadicWeight _ _)]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb N hN j hj f) (weight_pos _ _).le)
      (by positivity : 0 ≤ 3*64^|a| * Z)).trans
    unfold L M Z; exact le_of_eq (by ring)
  rw [gridDual_blocks ρ f z]
  apply ((norm_sum_le _ _).trans (sum_le_sum he)).trans
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun _ _ => (weight_pos _ _).le)) hL).trans
  unfold L M Z D; exact le_of_eq (by ring)

end Kawasaki
