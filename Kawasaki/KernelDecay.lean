import Kawasaki.SeriesDifference
import Kawasaki.Dyadic

/-! §2, l:blockkernel. Rapid pointwise decay of the continuous kernel by
finite differences in the unperiodized frequency variable. -/
open Finset Real
noncomputable section
namespace Kawasaki

def smoothKernel (ρ : Plane → ℝ) (J : ℝ) (v : Torus) := seriesT (cutSymbol ρ J) v

variable {ρ : Plane → ℝ} {J : ℝ}

theorem cut_forward (ρ : Plane → ℝ) (J : ℝ) (i : Fin 2) (m : ℕ) (k : Frequency) :
    forward (axisIndex i) (cutSymbol ρ J) m k =
      forward (J⁻¹ • unitVector i) ρ m (samplePoint J⁻¹ k) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp only [forward, ih, samplePoint_add, samplePoint_axis]

def enlargedBox (J : ℝ) (m : ℕ) := freqBox ⌈J*(2+(m:ℝ))⌉₊

theorem card_enlargedBox (hJ : 1 ≤ J) (m : ℕ) :
    ((enlargedBox J m).card:ℝ) ≤ (7+2*(m:ℝ))^2 * J^2 := by
  have hp : 0 < J := by linarith
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ J*(2+(m:ℝ)))
  rw [enlargedBox, card_freqBox, ← mul_pow]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  linarith

namespace Cutoff
variable (h : Cutoff ρ)
include h

theorem box : ∀ x, ρ x ≠ 0 → ‖x‖ ≤ 2 := by
  intro x hx
  have h2 : x.1^2+x.2^2 ≤ (2:ℝ)^2 := by
    by_contra! hlt
    exact hx (h.outside x (by linarith))
  simpa using box_of_disk h2

theorem cut_mem (hJ : 0 < J) (k : Frequency) (hk : cutSymbol ρ J k ≠ 0) :
    k ∈ freqBox ⌈2*J⌉₊ :=
  mem_freqBox.mpr (inBox_of_freqLen ((le_of_not_ge (mt (h.zero hJ) hk)).trans
    (Nat.le_ceil _)))

theorem kernel_eval (hJ : 0 < J) :
    smoothKernel ρ J = ⇑(trigSum (freqBox ⌈2*J⌉₊) (fun k => cutSymbol ρ J k)) := by
  funext v
  rw [trigSum_eval]
  exact seriesT_eval (h.cut_mem hJ) _

theorem kernel_cont (hJ : 0 < J) : Continuous (smoothKernel ρ J) := by
  rw [h.kernel_eval hJ]; exact ContinuousMap.continuous _

theorem forward_mem (hJ : 1 ≤ J) (i : Fin 2) (m : ℕ) (k : Frequency)
    (hk : forward (axisIndex i) (cutSymbol ρ J) m k ≠ 0) : k ∈ enlargedBox J m := by
  have hp : 0 < J := by linarith
  have hv : ‖J⁻¹ • unitVector i‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0<J⁻¹), unitVector_norm, mul_one]
    exact inv_le_one_of_one_le₀ hJ
  rw [cut_forward] at hk
  apply mem_freqBox.mpr
  apply point_in_box (by positivity : 0 < J⁻¹)
  apply (forward_support h.box hv m _ hk).trans
  rw [le_inv_mul_iff₀ hp]
  exact Nat.le_ceil _

theorem scaled_kernel (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 1 ≤ J → ∀ v : Torus,
      (J*‖v‖)^m * ‖smoothKernel ρ J v‖ ≤ C*J^2 := by
  obtain ⟨A,hA,ha⟩ := forward_axes h.smooth h.box m
  refine ⟨(7+2*(m:ℝ))^2 * A, by positivity, ?_⟩
  intro J hJ v
  have hp : 0 < J := by linarith
  obtain ⟨i,hi⟩ := axis_phase v
  have hfin (l : ℕ) : (Function.support (forward (axisIndex i) (cutSymbol ρ J) l)).Finite :=
    (enlargedBox J l).finite_toSet.subset (fun k hk => h.forward_mem hJ i l k hk)
  have hd := seriesT_decay _ m v hfin (h.forward_mem hJ i m)
  have ht : ‖v‖^m * ‖smoothKernel ρ J v‖ ≤
      (7+2*(m:ℝ))^2 * J^2 * (A*(J⁻¹)^m) := by
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg v)
      (show ‖v‖ ≤ ‖charT (axisIndex i) v-1‖ by linarith [norm_nonneg v]) m) (norm_nonneg _))
    apply hd.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (card_enlargedBox hJ m)
      (by positivity : 0 ≤ A*(J⁻¹)^m))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun k _ => ?_
    rw [cut_forward]
    exact ha i _ (by positivity) _
  rw [mul_pow, mul_assoc]
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ J^m)).trans
  rw [inv_pow]
  exact le_of_eq (by field_simp)

theorem kernel_decay (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 1 ≤ J → ∀ v : Torus,
      ‖smoothKernel ρ J v‖ ≤ C*J^2 / (1+J*‖v‖)^m := by
  obtain ⟨A,hA,ha⟩ := h.scaled_kernel 0
  obtain ⟨B,hB,hb⟩ := h.scaled_kernel m
  refine ⟨2^m * max A B,by positivity,?_⟩
  intro J hJ v
  have hp : 0 < J := by linarith
  rw [le_div_iff₀ (by positivity), mul_comm _ ((1+J*‖v‖)^m)]
  rcases le_total (J*‖v‖) 1 with ht|ht
  · have h' := ha J hJ v
    rw [pow_zero,one_mul] at h'
    rw [mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1+J*‖v‖ ≤ 2) m)
      (h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
        (norm_nonneg _) (by positivity)
  · apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show 1+J*‖v‖ ≤ 2*(J*‖v‖) by linarith) m) (norm_nonneg _))
    rw [mul_pow, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hb J hJ v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))) (by positivity)

end Cutoff
end Kawasaki
