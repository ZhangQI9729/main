import Kawasaki.WeightedMesh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Deterministic exponential kernels and their exact time integrals. -/
open MeasureTheory Filter Set
open Finset hiding Icc Ioc
open scoped Topology NNReal
noncomputable section
namespace Kawasaki
open JumpSystem
namespace OU
variable {f g X M : ℝ → ℝ} {a b c s t T : ℝ}

def kernel (c t r : ℝ) := Real.exp (c * (r-t))

theorem kernel_cont (c t : ℝ) : Continuous (kernel c t) := by unfold kernel; fun_prop

theorem kernel_deriv (c t r : ℝ) : HasDerivAt (kernel c t) (c*kernel c t r) r := by
  unfold kernel
  simpa only [mul_one,one_mul,mul_comm c] using
    (((hasDerivAt_id' r).sub_const t).const_mul c).exp

theorem kernel_integral (c t s r : ℝ) :
    c * (∫ u in s..r, kernel c t u) = kernel c t r - kernel c t s := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => kernel_deriv c t x)
    ((continuous_const.mul (kernel_cont _ _)).intervalIntegrable _ _)

@[simp] theorem kernel_end (c t : ℝ) : kernel c t t = 1 := by simp [kernel]

theorem kernel_sq (c t r : ℝ) : kernel c t r ^ 2 = kernel (2*c) t r := by
  rw [kernel,sq,← Real.exp_add,kernel]
  congr 1; ring

theorem variance_integral (hc : 0 < c) (t : ℝ) :
    (∫ r in (0:ℝ)..t, kernel c t r ^ 2) = (1 - kernel c t 0 ^ 2)/(2*c) := by
  simp_rw [kernel_sq]
  apply (eq_div_iff (by positivity : 2*c ≠ 0)).mpr
  rw [mul_comm,kernel_integral,kernel_end]

theorem decay (hc : 0 < c) : Tendsto (fun t => kernel c t 0) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  simpa [Function.comp_def,mul_neg] using
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))

def Equation (X M : ℝ → ℝ) (c T : ℝ) :=
  ∀ r ∈ Icc 0 T, M r = X r - X 0 + c * (∫ t in (0:ℝ)..r, X t)

theorem Equation.interval (h : Equation X M c T) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hx : Continuous X) : M t - M s = X t - X s + c * ∫ r in s..t, X r := by
  rw [h t ⟨hs.trans hst,ht⟩,h s ⟨hs,hst.trans ht⟩,
    ← intervalIntegral.integral_add_adjacent_intervals (b := s)
      (hx.intervalIntegrable _ _) (hx.intervalIntegrable _ _)]
  ring

end OU
end Kawasaki
