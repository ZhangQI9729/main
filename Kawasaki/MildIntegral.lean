import Kawasaki.MildFreeBound
import Kawasaki.ModeConvolution

/-! Interchanging the finite block with the time integral in the signed Duhamel term. -/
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

theorem heat_int (hν : 0 ≤ ν) (hi : Integrable (fun r => F r k) (timeLaw t)) :
    Integrable (fun r => heat 1 (ν*(t-r)) (F r) k) (timeLaw t) := by
  have hw := omega_nonneg k
  have hm : Continuous (fun r => ((omega k^1 * exp (-(omega k)^2*(ν*(t-r))) : ℝ):ℂ)) := by
    fun_prop
  refine hi.bdd_mul (c := omega k) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Complex.norm_real,Real.norm_eq_abs,pow_one,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right hw (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by simp [sq_nonneg]) (mul_nonneg hν (sub_nonneg.mpr hr.2))))

theorem heat_int_eq (ν t : ℝ) (F : ℝ → Spectrum) (k : Frequency) :
    convolution ν t F k = -∫ r, heat 1 (ν*(t-r)) (F r) k ∂timeLaw t := by
  have he (r) : heat 1 (ν*(t-r)) (F r) k =
      (omega k:ℂ) * ((relax (ν*omega k^2) t r:ℂ) * F r k) := by
    rw [heat,pow_one,Complex.ofReal_mul,mul_assoc,relax]
    rw [show -(omega k)^2*(ν*(t-r)) = -(ν*omega k^2)*(t-r) by ring]
  simp only [he,convolution,integral_const_mul,timeLaw,neg_mul]

theorem forced_block (hν : 0 ≤ ν) (hi : ∀ k, Integrable (fun r => F r k) (timeLaw t))
    (ρ : Plane → ℝ) (j : ℕ) (x : Torus) :
    block ρ j (convolution ν t F) x =
      -∫ r, block ρ j (heat 1 (ν*(t-r)) (F r)) x ∂timeLaw t := by
  simp only [block,trigSum_eval,heat_int_eq,mul_neg,neg_mul,sum_neg_distrib]
  rw [integral_finset_sum _ (fun k _ => ((heat_int hν (hi k)).const_mul
    (band ρ j k:ℂ)).mul_const (charT k x))]
  simp only [integral_mul_const,integral_const_mul]

end Kawasaki.Comparison

