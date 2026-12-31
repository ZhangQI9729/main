import Kawasaki.GridDualPair

/-! Translation modulus in normalized L¹ and cancellation of the kernel
of every positive block, including gridTop + 1. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {N : ℕ}

def gridShift (y : Grid N) (f : Grid N → ℂ) (x : Grid N) := f (x+y)

def gridModulus (θ : ℝ) (f : Grid N → ℂ) :=
  univ.sup' univ_nonempty (fun y => ‖gridPoint y‖^(-θ) * gridL1 (gridShift y f - f))

@[simp] theorem gridShift_zero (f : Grid N → ℂ) : gridShift 0 f = f := by
  funext x; rw [gridShift,add_zero]

theorem gridPoint_pos {x : Grid N} (hx : x ≠ 0) : 0 < ‖gridPoint x‖ := by
  have hc : centered x ≠ 0 := fun he => hx (by rw [← centered_cast x,he]; simp [index])
  exact (mul_pos (half_pos (mesh_pos N)) (freqLen_pos hc)).trans_le (gridPoint_len x)

theorem gridModulus_nonneg (θ : ℝ) (f : Grid N → ℂ) : 0 ≤ gridModulus θ f := by
  have hz : gridL1 (gridShift 0 f - f) = 0 := by simp [gridL1]
  have he := le_sup' (fun y => ‖gridPoint y‖^(-θ) * gridL1 (gridShift y f - f)) (mem_univ 0)
  rw [hz,mul_zero] at he
  exact he

theorem gridModulus_bound (θ : ℝ) (f : Grid N → ℂ) (y : Grid N) :
    gridL1 (gridShift y f - f) ≤ ‖gridPoint y‖^θ * gridModulus θ f := by
  by_cases hy : y = 0
  · have ht : gridL1 (gridShift y f - f) = 0 := by simp [hy,gridL1]
    rw [ht]
    exact mul_nonneg (by positivity) (gridModulus_nonneg _ _)
  have he := le_sup' (fun z => ‖gridPoint z‖^(-θ) * gridL1 (gridShift z f - f)) (mem_univ y)
  have hp := gridPoint_pos hy
  rw [Real.rpow_neg hp.le,inv_mul_le_iff₀ (by positivity)] at he
  exact he

theorem gridModulus_le {θ B : ℝ} (f : Grid N → ℂ) (hB : 0 ≤ B)
    (h : ∀ y, y ≠ 0 → gridL1 (gridShift y f - f) ≤ ‖gridPoint y‖^θ * B) :
    gridModulus θ f ≤ B := by
  apply (sup'_le_iff _ _).mpr
  intro y _
  by_cases hy : y = 0
  · have ht : gridL1 (gridShift y f - f) = 0 := by simp [hy,gridL1]
    rw [ht,mul_zero]; exact hB
  have hp := gridPoint_pos hy
  rw [Real.rpow_neg hp.le,inv_mul_le_iff₀ (by positivity)]
  exact h y hy

theorem gridL1_sum (b : Grid N → ℂ) (F : Grid N → Grid N → ℂ) :
    gridL1 (fun x => ∑ y, b y * F y x) ≤ ∑ y, ‖b y‖ * gridL1 (F y) := by
  unfold gridL1
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun x _ =>
    norm_sum_le univ (fun y => b y * F y x))) (sq_nonneg _)).trans
  simp only [norm_mul]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun y _ => by rw [← mul_sum,mul_left_comm]

theorem convGrid_left (b f : Grid N → ℂ) (x : Grid N) :
    convGrid b f x = ∑ y, b y * gridShift (-y) f x := by
  rw [convGrid,← Equiv.sum_comp (Equiv.subLeft x) (fun y => b y * gridShift (-y) f x)]
  exact sum_congr rfl fun y _ => by
    change _ = b (x-y) * f (x + -(x-y))
    rw [← sub_eq_add_neg,sub_sub_cancel]

theorem gridL1_shift (f : Grid N → ℂ) (y : Grid N) : gridL1 (gridShift y f) = gridL1 f :=
  congrArg (mesh N^2 * ·) (Equiv.sum_comp (Equiv.addRight y) (fun x => ‖f x‖))

theorem gridL1_conv (b f : Grid N → ℂ) :
    gridL1 (convGrid b f) ≤ (∑ y, ‖b y‖) * gridL1 f := by
  rw [show convGrid b f = _ from funext (convGrid_left b f)]
  simpa only [gridL1_shift,← sum_mul] using gridL1_sum b (fun y => gridShift (-y) f)

theorem gridL1_cancel {a : Frequency → ℝ} (hz : ∑ y, stencil N a y = 0)
    (θ : ℝ) (f : Grid N → ℂ) :
    gridL1 (gridOp a f) ≤ stencilMoment N a θ * gridModulus θ f := by
  have he : gridOp a f = fun x => ∑ y, stencil N a y * (gridShift (-y) f - f) x := by
    funext x
    rw [gridOp_conv,convGrid_left]
    simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,← sum_mul,hz,zero_mul,sub_zero]
  rw [he]
  apply (gridL1_sum _ (fun y => gridShift (-y) f - f)).trans
  rw [stencilMoment,sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [gridPoint_neg,norm_neg] using gridModulus_bound θ f (-y)

end Kawasaki
