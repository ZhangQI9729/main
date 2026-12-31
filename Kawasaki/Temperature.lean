import Kawasaki.Drift
import Kawasaki.Hermite
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! §§1, 2, 6. Powers in the temperature convention and the critical counterterm.
The counterterm is allowed to vary with the grid. -/
open Filter Real
open scoped Topology
noncomputable section
namespace Kawasaki

def fluctScale (d b ε : ℝ) := (ε^2)⁻¹ * amplitude d b ε ^ 2
def physRange (g b ε : ℝ) := ε / rangeParam g b ε
def tempScale (ε α β : ℝ) := ε^2 * (β - 1) / (2*α)
def criticalBeta (ε α δ C A : ℝ) := 1 + δ^2*C + 2*A*α/ε^2
def contactCoeff (A χ C β q : ℝ) := A*β*q + 3*χ*C*(β^3-1+β*q)

theorem critical_identity {ε α : ℝ} (hε : ε ≠ 0) (hα : α ≠ 0) (δ C A : ℝ) :
    tempScale ε α (criticalBeta ε α δ C A) = A + 3 * cubicScale ε α δ * C := by
  unfold tempScale criticalBeta cubicScale
  field_simp
  ring

theorem critical_cancellation (A χ C β q X : ℝ) :
    -(1-β*q)*(A+3*χ*C)*X + β^3*χ*X^3 =
      -A*X + β^3*χ*H 3 X C + contactCoeff A χ C β q*X := by
  rw [H_three, contactCoeff]
  ring

variable {ε a d g b : ℝ}

theorem fluct_power (hε : 0 < ε) (d b : ℝ) :
    fluctScale d b ε = d^2 * ε ^ (2*b-2) := by
  rw [fluctScale, amplitude, mul_pow, Real.rpow_sub hε, mul_comm (2:ℝ) b,
    Real.rpow_two ε, show b * 2 = b * (↑(2:ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast hε.le]
  ring

theorem phys_power (hε : 0 < ε) (g b : ℝ) :
    physRange g b ε = g⁻¹ * ε ^ (1-b) := by
  rw [physRange, rangeParam, Real.rpow_sub hε, Real.rpow_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem fluct_range (hε : 0 < ε) (g d b : ℝ) :
    fluctScale d b ε * physRange g b ε ^ 2 = d^2 / g^2 := by
  rw [fluct_power hε, phys_power hε, mul_pow, mul_mul_mul_comm,
    ← Real.rpow_mul_natCast hε.le, ← Real.rpow_add hε,
    show 2*b-2+(1-b)*(↑(2:ℕ):ℝ) = 0 by push_cast; ring, Real.rpow_zero]
  rw [mul_one, inv_pow, div_eq_mul_inv]

theorem fluct_amplitude (hε : 0 < ε) (d b : ℝ) :
    fluctScale d b ε * amplitude d b ε ^ 2 = d^4 * ε ^ (4*b-2) := by
  rw [fluct_power hε, amplitude, mul_pow, mul_mul_mul_comm,
    ← Real.rpow_mul_natCast hε.le, ← Real.rpow_add hε,
    show 2*b-2+b*(↑(2:ℕ):ℝ) = 4*b-2 by push_cast; ring]
  ring

theorem cubic_power (hε : 0 < ε) (a d b : ℝ) :
    cubicScale ε (accel a b ε) (amplitude d b ε) = d^2/(6*a) * ε ^ (4*b-2) := by
  rw [cubicScale, amplitude, accel, mul_pow]
  have he : ε ^ (4*b-2) = ε^2 * (ε^b)^2 / ε^(4-2*b) := by
    rw [show 4*b-2 = 2+b*(↑(2:ℕ):ℝ)-(4-2*b) by push_cast; ring, Real.rpow_sub hε,
      Real.rpow_add hε, Real.rpow_two, Real.rpow_mul_natCast hε.le]
  rw [he]
  ring

theorem cubic_critical (hε : 0 < ε) (a d : ℝ) :
    cubicScale ε (accel a (1/2) ε) (amplitude d (1/2) ε) = d^2/(6*a) := by
  rw [cubic_power hε, show (4:ℝ)*(1/2)-2 = 0 by norm_num, Real.rpow_zero, mul_one]

theorem critical_beta_power (hε : 0 < ε) (a d C A : ℝ) :
    criticalBeta ε (accel a (1/2) ε) (amplitude d (1/2) ε) C A =
      1 + (d^2*C + 2*A*a)*ε := by
  have he : (ε ^ (1/2:ℝ))^2 = ε := by
    rw [← Real.rpow_mul_natCast hε.le, show (1/2:ℝ)*(↑(2:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  rw [criticalBeta, accel, amplitude, mul_pow, he,
    show (4:ℝ)-2*(1/2) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  ring

theorem accel_over_mesh (hε : 0 < ε) (a b : ℝ) :
    accel a b ε / ε^2 = a * ε ^ (2-2*b) := by
  rw [accel, show (2:ℝ)-2*b = (4-2*b) - 2 by ring, Real.rpow_sub hε _ 2, Real.rpow_two,
    mul_div_assoc]

theorem range_balance (hε : 0 < ε) (a g b : ℝ) :
    ε^2/(2*accel a b ε) * physRange g b ε ^ 2 = 1/(2*a*g^2) := by
  rw [phys_power hε, mul_pow, ← Real.rpow_mul_natCast hε.le,
    show (1-b)*(↑(2:ℕ):ℝ) = 2-2*b by push_cast; ring]
  have hs : accel a b ε = a * ε ^ (2-2*b) * ε^2 :=
    (div_eq_iff (by positivity : ε^2 ≠ 0)).mp (accel_over_mesh hε a b)
  have hp : 0 < ε ^ (2-2*b) := by positivity
  rw [hs]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
  field_simp

end Kawasaki

