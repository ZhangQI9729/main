import Kawasaki.GridMultiplier
import Kawasaki.KernelOperator

/-! §2, l:blockkernel. Grid Lᵖ estimates and the extension estimate
for an arbitrary symbol whose stencil has controlled absolute mass. -/
open MeasureTheory Finset Real
noncomputable section
namespace Kawasaki

def evalMoment (N : ℕ) (a : Frequency → ℝ) (θ : ℝ) (v : Torus) :=
  ∑ y : Grid N, ‖evalKernel N a (v-gridPoint y)‖ * ‖v-gridPoint y‖ ^ θ

def stencilMoment (N : ℕ) (a : Frequency → ℝ) (θ : ℝ) :=
  ∑ z : Grid N, ‖stencil N a z‖ * ‖gridPoint z‖ ^ θ

variable {N : ℕ} {a : Frequency → ℝ} {C p B : ℝ}

theorem evalMoment_grid (a : Frequency → ℝ) (θ : ℝ) (x : Grid N) :
    evalMoment N a θ (gridPoint x) = stencilMoment N a θ := by
  unfold stencilMoment
  rw [← Equiv.sum_comp (Equiv.subLeft x)]
  simp only [evalMoment,show ∀ y, (Equiv.subLeft x) y = x-y from fun _ => rfl,stencil,gridPoint_sub]

theorem stencil_mass (N : ℕ) (a : Frequency → ℝ) :
    stencilMoment N a 0 = ∑ z, ‖stencil N a z‖ := by simp [stencilMoment]

theorem gridOp_Lp (hC : 0 < C) (ha : stencilMoment N a 0 ≤ C) (hp : 1 ≤ p)
    (f : Grid N → ℂ) :
    mesh N^2 * ∑ x, ‖gridOp a f x‖^p ≤ C^p * (mesh N^2 * ∑ x, ‖f x‖^p) := by
  let K (x y : Grid N) := stencil N a (x-y)
  rw [stencil_mass] at ha
  have hb (x y : Grid N) : ‖K x y‖ ≤ C :=
    (single_le_sum (f := fun z => ‖stencil N a z‖) (fun _ _ => norm_nonneg _)
      (mem_univ (x-y))).trans ha
  have hr (x : Grid N) : (∫ y, ‖K x y‖ ∂Measure.count) ≤ C := by
    rw [integral_count]
    exact (Equiv.sum_comp (Equiv.subLeft x) (fun z => ‖stencil N a z‖)).trans_le ha
  have hc (y : Grid N) : (∫ x, ‖K x y‖ ∂Measure.count) ≤ C := by
    rw [integral_count]
    exact (Equiv.sum_comp (Equiv.subRight y) (fun z => ‖stencil N a z‖)).trans_le ha
  have he := kernel_operator hC hp (K := K) (f := f) (measurable_of_countable _)
    hb hr hc Integrable.of_finite Integrable.of_finite
  simp only [integral_count] at he
  rw [gridOp_conv,mul_left_comm (C^p)]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem gridOp_eval_le (v : Torus) (ha : evalMoment N a 0 v ≤ C)
    {f : Grid N → ℂ} (hB : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖extension (gridOp a f) v‖ ≤ C * B := by
  rw [gridOp_eval]
  simp only [evalMoment, Real.rpow_zero, mul_one] at ha
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right ha hB)
  rw [sum_mul]
  exact sum_le_sum fun y _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hf y) (norm_nonneg _)

theorem gridOp_Linfty (ha : stencilMoment N a 0 ≤ C)
    {f : Grid N → ℂ} (hB : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B) (x : Grid N) :
    ‖gridOp a f x‖ ≤ C * B := by
  rw [← extension_restrict (gridOp a f)]
  exact gridOp_eval_le _ ((evalMoment_grid _ _ _).trans_le ha) hB hf

namespace Cutoff
variable {ρ : Plane → ℝ} (h : Cutoff ρ)
include h

theorem evalKernel_cut {J : ℝ} (hJ : 0 < J) (hN : 2*J ≤ N) (v : Torus) :
    evalKernel N (cutSymbol ρ J) v = ((mesh N:ℂ)^2)*smoothKernel ρ J v := by
  rw [evalKernel,h.kernel_eval hJ,trigSum_eval,trigSum_eval]
  congr 1
  symm
  apply sum_subset (freqBox_mono (Nat.ceil_le.mpr hN))
  intro k _ hk
  have he := not_ne_iff.mp (mt (h.cut_mem hJ k) hk)
  simp [he]

theorem evalMoment_cut {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 1 ≤ J → ∀ N : ℕ, 2*J ≤ N → ∀ v : Torus,
      evalMoment N (cutSymbol ρ J) θ v ≤ C / J^θ := by
  obtain ⟨C,hC,hb⟩ := h.shifted_sum hθ
  refine ⟨C,hC,fun J hJ N hN v => ?_⟩
  have hp : 0 < J := by linarith
  have ht : J * mesh N ≤ 1 := by
    rw [mesh,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  simpa only [evalMoment, h.evalKernel_cut hp hN, norm_mul, norm_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_assoc,← mul_sum] using hb J hJ N ht v

theorem grid_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 1 ≤ J → ∀ N : ℕ, 2*J ≤ N →
       stencilMoment N (cutSymbol ρ J) 0 ≤ C ∧
       (∀ p : ℝ, 1 ≤ p → ∀ f : Grid N → ℂ, mesh N^2 * ∑ x, ‖gridOp (cutSymbol ρ J) f x‖^p
          ≤ C^p * (mesh N^2 * ∑ x, ‖f x‖^p)) ∧
       (∀ f : Grid N → ℂ, ∀ B : ℝ, 0 ≤ B → (∀ x, ‖f x‖ ≤ B) →
          ∀ v : Torus, ‖extension (gridOp (cutSymbol ρ J) f) v‖ ≤ C*B) := by
  obtain ⟨C,hC,hb⟩ := h.evalMoment_cut (θ := 0) le_rfl
  simp only [Real.rpow_zero, div_one] at hb
  refine ⟨C,hC,fun J hJ N hN => ?_⟩
  have ha := hb J hJ N hN (gridPoint (0 : Grid N))
  rw [evalMoment_grid] at ha
  exact ⟨ha, fun _ hp => gridOp_Lp hC ha hp,
    fun _ _ hB hf v => gridOp_eval_le v (hb J hJ N hN v) hB hf⟩

end Cutoff
end Kawasaki
