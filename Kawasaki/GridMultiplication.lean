import Kawasaki.ProductEstimate

/-! §2, e:gridmult and the positive regularity grid algebra, with
pointwise products and the actual maximum over grid blocks. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {N : ℕ} {s t C : ℝ}

theorem gridOp_sum {I : Type*} (a : Frequency → ℝ) (S : Finset I) (f : I → Grid N → ℂ) :
    gridOp a (∑ p ∈ S, f p) = ∑ p ∈ S, gridOp a (f p) := by
  funext x
  simp only [gridOp_conv,convGrid,sum_apply,mul_sum]
  exact sum_comm

theorem gridBlock_product (ρ : Plane → ℝ) (l : ℕ) (f g : Grid N → ℂ) :
    gridBlock ρ l (f*g) = ∑ p ∈ gridLevels N ×ˢ gridLevels N,
      gridBlock ρ l (gridBlock ρ p.1 f * gridBlock ρ p.2 g) := by
  conv_lhs => rw [← gridBlock_sum ρ f,← gridBlock_sum ρ g,sum_mul_sum]
  rw [sum_product]
  simp only [gridBlock,gridOp_sum]

theorem Cutoff.grid_operator (h : Cutoff ρ) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 16 ≤ N → ∀ j ∈ gridLevels N, ∀ f : Grid N → ℂ,
      ‖gridBlock ρ j f‖ ≤ A * ‖f‖ := by
  obtain ⟨A,hA,ha⟩ := h.block_moment (θ := 0) le_rfl
  refine ⟨A,hA,fun N hN j hj f => ?_⟩
  have he := (ha N hN).2 j hj
  simp only [dyadicWeight,Real.rpow_zero,one_pow,one_mul] at he
  exact (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ A * ‖f‖)).mpr
    (gridOp_Linfty he (norm_nonneg _) (norm_le_pi_norm f))

theorem ProductRule.grid (r : ProductRule s t C) (h : Cutoff ρ) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 16 ≤ N → ∀ f g : Grid N → ℂ,
      gridNorm ρ t (f*g) ≤ D * gridNorm ρ s f * gridNorm ρ t g := by
  obtain ⟨A,hA,hb⟩ := h.grid_operator
  refine ⟨C*A,mul_pos r.pos hA,fun N hN f g => gridNorm_le.mpr (fun l hl => ?_)⟩
  have hf := gridNorm_nonneg ρ s f
  have hg := gridNorm_nonneg ρ t g
  rw [gridBlock_product,show C*A*gridNorm ρ s f * gridNorm ρ t g =
      C*(A*gridNorm ρ s f * gridNorm ρ t g) by ring]
  apply r.finite _ _ _ (by positivity)
  rintro ⟨i,j⟩ hp hn
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  refine ⟨h.grid_product_interacts hi hj hl hn,?_⟩
  apply (hb N hN l hl _).trans
  apply (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul
    (gridBlock_norm_le ρ s hi f) (gridBlock_norm_le ρ t hj g) (norm_nonneg _)
    (mul_nonneg (weight_pos _ _).le hf))) hA.le).trans
  exact le_of_eq (by ring)

theorem Cutoff.grid_multiply (h : Cutoff ρ) {γ a : ℝ} (ha : 0 < a) (hs : a < γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 16 ≤ N → ∀ f g : Grid N → ℂ,
      gridNorm ρ (-a) (f*g) ≤ D * gridNorm ρ γ f * gridNorm ρ (-a) g :=
  (mixed_rule ha hs).choose_spec.grid h

theorem Cutoff.grid_algebra (h : Cutoff ρ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 16 ≤ N → ∀ f g : Grid N → ℂ,
      gridNorm ρ γ (f*g) ≤ D * gridNorm ρ γ f * gridNorm ρ γ g :=
  (algebra_rule hγ).choose_spec.grid h

end Kawasaki
