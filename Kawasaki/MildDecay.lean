import Kawasaki.MildAxes

/-! Spatial decay of the annular heat kernels, uniformly in their rescaled time. -/
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
open Finset
variable {F : ℝ → Spectrum} {z : Spectrum} {f : ℝ → ℝ} {r T : ℝ}

variable {P g : Plane → ℝ} {c d γ : ℝ} {L : ℝ} {m : ℕ}
open scoped ComplexConjugate

namespace GapSymbol
variable (h : GapSymbol P g)
include h

theorem scaled_kernel (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ J : ℝ, 1 ≤ J → ∀ v : Torus,
      (J*‖v‖)^m * ‖smoothKernel (damp P g t) J v‖ ≤ C*J^2 := by
  obtain ⟨A,hA,ha⟩ := h.axes m
  refine ⟨(7+2*(m:ℝ))^2 * A, by positivity, ?_⟩
  intro t ht' J hJ v
  have hp : 0 < J := by linarith
  obtain ⟨i,hi⟩ := axis_phase v
  have hfin (l : ℕ) : (Function.support (forward (axisIndex i) (cutSymbol (damp P g t) J) l)).Finite :=
    (enlargedBox J l).finite_toSet.subset (fun k hk => diff_mem (h.support t) hJ i l k hk)
  have hd := seriesT_decay _ m v hfin (diff_mem (h.support t) hJ i m)
  have ht : ‖v‖^m * ‖smoothKernel (damp P g t) J v‖ ≤
      (7+2*(m:ℝ))^2 * J^2 * (A*(J⁻¹)^m) := by
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg v)
      (show ‖v‖ ≤ ‖charT (axisIndex i) v-1‖ by linarith [norm_nonneg v]) m) (norm_nonneg _))
    apply hd.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (card_enlargedBox hJ m)
      (by positivity : 0 ≤ A*(J⁻¹)^m))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun k _ => ?_
    rw [cut_forward]
    exact ha t ht' i _ (by positivity) _
  rw [mul_pow, mul_assoc]
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ J^m)).trans
  rw [inv_pow]
  exact le_of_eq (by field_simp)

theorem kernel_decay (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ J : ℝ, 1 ≤ J → ∀ v : Torus,
      ‖smoothKernel (damp P g t) J v‖ ≤ C*J^2 / (1+J*‖v‖)^m := by
  obtain ⟨A,hA,ha⟩ := h.scaled_kernel 0
  obtain ⟨B,hB,hb⟩ := h.scaled_kernel m
  refine ⟨2^m * max A B,by positivity,?_⟩
  intro t ht' J hJ v
  have hp : 0 < J := by linarith
  rw [le_div_iff₀ (by positivity), mul_comm _ ((1+J*‖v‖)^m)]
  rcases le_total (J*‖v‖) 1 with ht|ht
  · have h' := ha t ht' J hJ v
    rw [pow_zero,one_mul] at h'
    rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1+J*‖v‖ ≤ 2) m)
      (h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
        (norm_nonneg _) (by positivity)
  · apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show 1+J*‖v‖ ≤ 2*(J*‖v‖) by linarith) m) (norm_nonneg _))
    rw [mul_pow, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hb t ht' J hJ v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))) (by positivity)


end GapSymbol
end Kawasaki.Comparison

