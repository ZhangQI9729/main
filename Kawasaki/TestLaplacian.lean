import Kawasaki.TorusGradient
import Kawasaki.DriftTests

/-! The Laplacian on real trigonometric polynomials, using actual coordinate derivatives. -/
open MeasureTheory Filter Real Finset
open scoped Topology Real ComplexConjugate
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}

def axisDerivative (i : Fin 2) (f : Torus → ℝ) (v : Torus) :=
  deriv (fun t => f (v+axisStep i t)) 0

def torusLap (f : Torus → ℝ) (v : Torus) := ∑ i, axisDerivative i (axisDerivative i f) v

theorem derivative_test (S : Finset Frequency) (z : Spectrum) (i : Fin 2) :
    axisDerivative i (realTest S z) = realTest S (fun k => gradSymbol k i * z k) := by
  funext v
  rw [axisDerivative,(testGradient_eq S z v i).deriv]
  simp only [testGradient,torusWave,realTest,trigSum_eval,Complex.re_sum]

theorem lap_test (S : Finset Frequency) (z : Spectrum) :
    torusLap (realTest S z) = realTest S (lapCoeff z) := by
  funext v
  simp only [torusLap,derivative_test,realTest,trigSum_eval,Complex.re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← Complex.re_sum,lapCoeff,omega,Complex.ofReal_neg,Complex.ofReal_sum,
    ← sum_neg_distrib,sum_mul,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [gradSymbol,← mul_assoc _ _ (z k)]
  congr 2
  push_cast
  linear_combination 4*(angle k i:ℂ)^2 * Complex.I_sq

theorem drift_test (S : Finset Frequency) (z : Spectrum) (ν A : ℝ) (v : Torus) :
    realTest S (linearCoeff ν A z) v =
      -ν * torusLap (torusLap (realTest S z)) v - A * torusLap (realTest S z) v := by
  rw [lap_test,lap_test]
  simp only [realTest,trigSum_eval,Complex.re_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  simp [linearCoeff,lapCoeff,sq,Complex.mul_re,Complex.mul_im]
  ring

end Kawasaki

