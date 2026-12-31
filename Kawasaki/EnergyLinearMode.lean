import Kawasaki.EnergyLinearCost

/-! Energy of a Fourier mode after subtracting a convolution with the same driving path. -/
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
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}

theorem linear_mode_cost {r : ℝ} (hr : 0 < r) (hν : 0 < ν) (A χ x y z : ℝ) :
    2*(x/r)*(-ν*r^2*x + A*r*y - χ*r*z) + ν*(r*x^2) ≤
      2/ν * (A^2*(y^2/r) + χ^2*(z^2/r)) := by
  field_simp
  nlinarith [sq_nonneg (ν*r*x - (A*y-χ*z)),sq_nonneg (A*y+χ*z)]

def linearSlope (ν A χ : ℝ) (J : ℕ) (i : RealMode) (x y f : Rough H) :=
  filterMode ρ J i * (velocity ν A χ i x f - velocity ν 0 0 i y 0)

def linearFlux (ν A χ : ℝ) (J : ℕ) (x y f : Rough H) :=
  ∑ i ∈ cut (2*J), 2*(project J (x-y) i/rate i) * linearSlope ν A χ J i x y f

theorem linear_slope (ν A χ : ℝ) (J : ℕ) (i : RealMode) (x y f : Rough H) :
    linearSlope ν A χ J i x y f = -ν*rate i^2*project J (x-y) i +
      A*rate i*project J x i - χ*rate i*project J f i := by
  rw [project_sub,Pi.sub_apply]
  simp only [linearSlope,velocity_mode,project_eq]
  ring

theorem linear_flux (hν : 0 < ν) (A χ : ℝ) (J : ℕ) (x y f : Rough H) :
    linearFlux ν A χ J x y f + ν * gradient J (x-y) ≤
      2/ν * (A^2*‖loc x‖^2 + χ^2*‖loc f‖^2) := by
  have he : 2/ν * (A^2*mSq J x + χ^2*mSq J f) ≤
      2/ν * (A^2*‖loc x‖^2 + χ^2*‖loc f‖^2) := by
    gcongr <;> apply mSq_le
  apply le_trans _ he
  simp only [linearFlux,gradient,grad,mSq,mass,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [linear_slope]
  exact linear_mode_cost (rate_pos i) hν A χ _ _ _

end Kawasaki.Energy

