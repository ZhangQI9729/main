import Kawasaki.FreeEnergy

/-! Uniform precision gap and conversion from inverse temperatures to
variances in the stable regime. -/
open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate NNReal ENNReal
noncomputable section
namespace Kawasaki
variable {D a d ν A M : ℝ} {k : Frequency} {i : RealMode}
namespace Wick
open RealMode Quadratic

variable {r : ℝ}

theorem gap (hD : 0 < D) (hr : r < 4*π^2*D) :
    ∃ c > 0, ∀ i, c ≤ 1-r*weight D i := by
  have hd : 0 < 4*π^2*D := by positivity
  refine ⟨1 - max r 0 / (4*π^2*D),sub_pos.mpr ((div_lt_one hd).mpr (max_lt hr hd)),?_⟩
  intro i
  have hi := rate_pos i
  rw [weight,← div_eq_mul_inv]
  apply sub_le_sub_left
  apply div_le_div₀ (le_max_right r 0) (le_max_left r 0) hd
  rw [mul_comm D]
  exact mul_le_mul_of_nonneg_right (lowest_omega i.1.nonzero) hD.le

theorem scale_pos (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) : 0 < wickScale a d ν := by
  unfold wickScale; positivity

theorem scale_gap (ha : 0 < a) (hd : 0 < d) (hA : A < 4*π^2*ν) :
    wickScale a d A < 4*π^2*wickScale a d ν := by
  unfold wickScale
  rw [← mul_div_assoc]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

theorem shift_precision (hD : 0 < D) (r : ℝ) (i : RealMode) :
    shifted (weight D) r i = (D * rate i - r)⁻¹ := by
  have hi := rate_pos i
  rw [shifted,weight,← div_eq_mul_inv,one_sub_div (by positivity),div_div_eq_mul_div,
    inv_mul_cancel₀ (by positivity),one_div]

theorem shift_coeff (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (A : ℝ) :
    shifted (weight (wickScale a d ν)) (wickScale a d A) = OU.equilibriumVar a d ν A := by
  funext i
  rw [shift_precision (scale_pos ha hd hν),wickScale,wickScale,OU.equilibriumVar,
    div_mul_eq_mul_div,← sub_div,inv_div,show 2*ν*rate i-2*A = 2*(ν*rate i-A) by ring]

end Wick
end Kawasaki
