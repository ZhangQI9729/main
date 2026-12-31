import Kawasaki.FreeProjection
import Kawasaki.GreenLower

/-! Two-sided logarithmic growth for both regularizations in §1. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {J N : ℕ}
namespace Chaos
open RealMode
variable {ρ : Plane → ℝ} {D : ℝ}

theorem variance_log (H : Cutoff ρ) (hD : 0 < D) (sharp : Bool) (hJ : 0 < J) :
    scale D * log (J:ℝ) ≤ variance ρ D sharp J ∧
    variance ρ D sharp J ≤ scale D * (8 * (1 + log 5 + log (J:ℝ))) := by
  have hs : 0 < scale D := by unfold scale; positivity
  have hp := mask_pass H sharp hJ
  have ht (k : Frequency) : 0 ≤ freeVariance D k := by rw [free_eq]; positivity
  unfold variance
  constructor
  · apply (mul_le_mul_of_nonneg_left (green_lower_half hJ) hs.le).trans
    rw [mul_sum]
    have hh : J/2 ≤ 2*J := by omega
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (freqBox_mono hh)
      (fun k _ _ => mul_nonneg (sq_nonneg _) (ht k)))
    apply sum_le_sum
    intro k hk
    have hb := freqLen_box (mem_freqBox.mp hk)
    have h₁ : 2*(↑(J/2:ℕ):ℝ) ≤ (J:ℝ) := by exact_mod_cast Nat.mul_div_le J 2
    rw [hp.one _ (hb.trans h₁),one_pow,one_mul,free_eq]
  apply (sum_le_sum fun k _ => mul_le_of_le_one_left (ht k)
    (pow_le_one₀ (hp.nonneg _) (hp.le_one _))).trans
  simp only [free_eq,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hs.le
  apply (green_sum (2*J)).trans
  rw [mesh,Real.log_inv,abs_neg,abs_of_nonneg (Real.log_nonneg (by simp))]
  push_cast
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have he := log_le_log (show (0:ℝ) < 2*(2*J)+1 by positivity)
    (show (2:ℝ)*(2*J)+1 ≤ 5*J by linarith)
  rw [log_mul (by norm_num) (by positivity)] at he
  linarith

theorem both_log (H : Cutoff ρ) (hD : 0 < D) (hJ : 0 < J) :
    let g c := scale D * log (J:ℝ) ≤ c ∧ c ≤ scale D * (8 * (1 + log 5 + log (J:ℝ)))
    g (counterterm D J) ∧ g (smoothVariance ρ D J) := by
  rw [← disk_variance ρ]
  exact ⟨variance_log H hD true hJ,variance_log H hD false hJ⟩

end Chaos

end Kawasaki

