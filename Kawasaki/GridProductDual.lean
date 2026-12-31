import Kawasaki.GridTranslation

/-! §2, e:trigrid. Cauchy–Schwarz and the product difference identity. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {N : ℕ} {θ a : ℝ} {ρ : Plane → ℝ}

theorem gridL1_add (f g : Grid N → ℂ) : gridL1 (f+g) ≤ gridL1 f + gridL1 g := by
  unfold gridL1
  rw [← mul_add,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => norm_add_le _ _) (sq_nonneg _)

theorem gridL1_mul (f g : Grid N → ℂ) :
    gridL1 (f*g) ≤ √(gridL2Sq f)*√(gridL2Sq g) := by
  simp only [gridL1,Pi.mul_apply,norm_mul,gridL2Sq,Real.sqrt_mul (sq_nonneg _),
    sqrt_sq (mesh_pos N).le]
  apply (mul_le_mul_of_nonneg_left
    (Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => ‖f x‖) (fun x => ‖g x‖)) (sq_nonneg _)).trans
  exact le_of_eq (by ring)

theorem gridL2_shift (f : Grid N → ℂ) (y : Grid N) :
    gridL2Sq (gridShift y f) = gridL2Sq f :=
  congrArg (mesh N^2 * ·) (Equiv.sum_comp (Equiv.addRight y) (fun x => ‖f x‖^2))

theorem gridL1_mul_shift (hθ : 0 < θ) (hl : θ ≤ 1) (y : Grid N) (f g : Grid N → ℂ) :
    gridL1 (gridShift y (f*g) - f*g) ≤
      ‖gridPoint y‖^θ * (4*√(gridHSq θ f) * √(gridHSq θ g)) := by
  have he : gridShift y (f*g) - f*g = (gridShift y f-f)*gridShift y g + f*(gridShift y g-g) := by
    funext x
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,gridShift]
    ring
  rw [he]
  apply (gridL1_add _ _).trans
  apply (add_le_add (gridL1_mul _ _) (gridL1_mul _ _)).trans
  rw [gridL2_shift]
  apply (add_le_add
    (mul_le_mul (gridShift_L2 hθ hl y f) (sqrt_le_sqrt (gridL2_le_sob hθ.le g))
      (by positivity) (by positivity))
    (mul_le_mul (sqrt_le_sqrt (gridL2_le_sob hθ.le f)) (gridShift_L2 hθ hl y g)
      (by positivity) (by positivity))).trans
  exact le_of_eq (by ring)

theorem Cutoff.grid_triple (h : Cutoff ρ) (hθ : 0 < θ) (hl : θ ≤ 1) (ha : a < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N → ∀ f g z : Grid N → ℂ,
      ‖gridDual (f*g) z‖ ≤ C * gridNorm ρ (-a) z * √(gridHSq θ f)*√(gridHSq θ g) := by
  obtain ⟨C,hC,hb⟩ := h.grid_duality hθ ha
  refine ⟨5*C,by positivity,fun N hN f g z => ?_⟩
  have hu := (gridL1_mul f g).trans
    (mul_le_mul (sqrt_le_sqrt (gridL2_le_sob hθ.le f)) (sqrt_le_sqrt (gridL2_le_sob hθ.le g))
      (by positivity) (by positivity))
  have hv := gridModulus_le (θ := θ) (f*g)
    (by positivity : 0 ≤ 4*√(gridHSq θ f) * √(gridHSq θ g))
    (fun y _ => gridL1_mul_shift hθ hl y f g)
  apply (hb N hN (f*g) z).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hu hv)
    (mul_nonneg hC.le (gridNorm_nonneg _ _ _))).trans
  exact le_of_eq (by ring)

end Kawasaki
