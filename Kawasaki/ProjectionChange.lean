import Kawasaki.PowerChange

/-! A polynomial estimate for the positive-order norm of a finite spectral increment. -/
open MeasureTheory Filter Finset
open scoped Topology ContDiff ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki
namespace Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a γ s t C D : ℝ}
    {u z : Spectrum} {f g : C(Torus,ℂ)} {m J : ℕ}
variable {b : Bool}
open Chaos

theorem mask_abs (H : Cutoff ρ) (b : Bool) (J : ℝ) (k : Frequency) :
    ‖(radiusMask ρ b J k:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  cases b
  · simp only [radiusMask,Bool.false_eq_true,if_false]
    rw [abs_of_nonneg (show 0 ≤ cutSymbol ρ J k from H.nonneg _)]
    exact H.cut_le_one J k
  simp only [radiusMask,if_true]
  split <;> norm_num

theorem projection_norm (H : Cutoff ρ) (D : ℝ) (b : Bool) (R : ℝ) (J : ℕ) (hj : R ≤ (J:ℝ)) (z : Spectrum) :
    ‖Chaos.powerAt H 1 D 1 b R z‖ ≤
      2*(1+4*(J:ℝ))*∑ k ∈ freqBox (2*J), ‖z k‖ := by
  have ht : SmoothT (cutAt ρ b R z) := trigSum_smooth _ _
  apply little_of_bound
  rw [powerAt_coeff,polynomialAt,hermiteT]
  apply (ht.rapid.besov H 1).mono
  rw [abs_one,Real.rpow_one]
  simp only [Real.rpow_one,cutAt,Chaos.project,fourierT_sum]
  rw [tsum_eq_sum (s := freqBox (2*J))]
  · rw [mul_assoc]
    conv_rhs => rhs; rw [mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) (by norm_num)
    split
    case isFalse => simp only [norm_zero,mul_zero]; positivity
    rw [norm_mul]
    have h := freqLen_box (mem_freqBox.mp hk)
    push_cast at h
    have hk' := freqLen_nonneg k
    exact mul_le_mul (by linarith) (mul_le_of_le_one_left (norm_nonneg _) (mask_abs H b R k))
      (by positivity) (by positivity)
  intro k hk
  have hm : ⌈2*R⌉₊ ≤ 2*J := Nat.ceil_le.mpr (by push_cast; linarith)
  rw [if_neg (show k ∉ freqBox ⌈2*R⌉₊ from fun h => hk (freqBox_mono hm h))]
  simp

theorem projection_change (H : Cutoff ρ) (D : ℝ) (b : Bool) (R : ℝ) (J : ℕ) (hj : R ≤ (J:ℝ)) (u z : Spectrum) :
    ‖Chaos.powerAt H 1 D 1 b R u - Chaos.powerAt H 1 D 1 b R z‖ ≤
      2*(1+4*(J:ℝ))*∑ k ∈ freqBox (2*J), ‖u k-z k‖ := by
  have he : Chaos.powerAt H 1 D 1 b R (u-z) =
      Chaos.powerAt H 1 D 1 b R u - Chaos.powerAt H 1 D 1 b R z := by
    apply coeff_injective H 1
    rw [coeff_sub,powerAt_coeff,powerAt_coeff,powerAt_coeff,polynomialAt,polynomialAt,polynomialAt,
      hermiteT,hermiteT,hermiteT,eq_sub_iff_add_eq,← Comparison.fourier_add,← projected_add,
      sub_add_cancel]
  rw [← he]
  exact projection_norm _ _ _ _ _ hj _

end Wick

end Kawasaki

