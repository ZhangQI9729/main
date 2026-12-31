import Kawasaki.EnergyMixedCharge

/-! Coercivity when the testing projection is lower than the projection in the nonlinearity. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {N : ℕ} {f g v w z u r x y : Grid N → ℝ} {C D F R Z : ℝ} {B P U G L E : ℝ}
open Auxiliary (cx gn)

theorem low_point (x y : ℝ) :
    -2*(x*y^3) + (y*y)^2/4 + ((x*y)^2+(y*y)^2)/16 ≤ ((x-y)*(x-y))^2 := by
  have ha : -2*(x*y^3) + (y*y)^2/2 ≤ ((x-y)*(x-y))^2/2 := by
    linarith only [sq_nonneg ((x-y)^2-y^2),sq_nonneg (x*y)]
  have hb : (x*y)^2 ≤ 3*(y*y)^2 + ((x-y)*(x-y))^2 := by
    linarith only [sq_nonneg ((x-y)^2-y^2),sq_nonneg ((x-y)*y-y^2)]
  linarith only [ha,hb,sq_nonneg ((x-y)*(x-y))]

theorem low_cube (v w : Grid N → ℝ) :
    -2*dot v (w^3) + (1/4)*two (w*w)^2 + (1/16)*(two (v*w)^2+two (w*w)^2) ≤
      two ((v-w)*(v-w))^2 := by
  simp only [two_sq,dot,gridPair,mul_left_comm (-2:ℝ) (mesh N ^ 2),
    mul_left_comm ((1:ℝ)/4) (mesh N ^ 2),mul_left_comm ((1:ℝ)/16) (mesh N ^ 2),
    ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simpa only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,sq,div_eq_inv_mul,mul_one]
    using low_point (v i) (w i)

theorem low_expand (hw : w = x-z) (t : ℝ) (v : Grid N → ℝ) :
    dot v (poly 3 t x) = dot v (w^3) + 3*dot (v*w*w) z +
      3*dot (v*w) (poly 2 t z) + dot v (poly 3 t z) := by
  simp only [dot,gridPair,mul_left_comm (3:ℝ) (mesh N ^ 2),
    ← mul_add,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [hw,Pi.sub_apply,Pi.pow_apply,Pi.mul_apply,poly,H_three,H_two]
  ring

theorem fraction_split (hn : 0 < ν) (hc : 0 ≤ χ) :
    2*fraction ν χ ≤ ν/32 ∧ 2*fraction ν χ ≤ χ/16 := by
  unfold fraction
  constructor <;> field_simp <;> nlinarith

end Kawasaki.Energy

