import Kawasaki.EnergyEquation

/-! Stability of the energy class under subtraction. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}

theorem row_sub (ρ : Plane → ℝ) (J : ℕ) (p q : Phase) :
    row ρ J (spectrum 0 (p-q)) =
      row ρ J (spectrum 0 p) - row ρ J (spectrum 0 q) := by
  funext i
  simp only [row,spectrum_read,amplitudes,lp.coeFn_sub,Pi.sub_apply,mul_sub]

theorem waves_sub (J N : ℕ) (a b : RealMode → ℝ) :
    waves J N (a-b) = waves J N a - waves J N b := by
  funext j
  simp only [waves,series,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem slice_sub (ρ : Plane → ℝ) (J : ℕ) (p q : Phase) :
    slice ρ J (p-q) = slice ρ J p - slice ρ J q := by
  rw [slice,row_sub,waves_sub]; rfl

theorem grad_sub (J : ℕ) (a b : RealMode → ℝ) :
    grad J (a-b) ≤ 2*(grad J a + grad J b) := by
  rw [grad,grad,grad,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply,← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a i+b i)]) (rate_pos _).le

theorem gradAt_sub (ρ : Plane → ℝ) (J : ℕ) (p q : Phase) :
    gradAt ρ J (p-q) ≤ 2 * (gradAt ρ J p + gradAt ρ J q) := by
  rw [gradAt,row_sub]
  exact grad_sub _ _ _

theorem fourthAt_sub (ρ : Plane → ℝ) (J : ℕ) (p q : Phase) :
    fourthAt ρ J (p-q) ≤ 8 * (fourthAt ρ J p + fourthAt ρ J q) := by
  simp only [fourthAt,slice_sub,two_sq,dot,gridPair,← mul_add,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm (8:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (Kawasaki.mesh (quadN J)))
  simp only [Pi.mul_apply,Pi.sub_apply]
  generalize slice ρ J p j = a
  generalize slice ρ J q j = b
  nlinarith [pow_le_pow_left₀ (sq_nonneg (a-b))
    (show (a-b)^2 ≤ 2*(a^2+b^2) by nlinarith [sq_nonneg (a+b)]) 2,sq_nonneg (a^2-b^2)]

end Kawasaki.Energy

