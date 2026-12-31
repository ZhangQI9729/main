import Kawasaki.EnergyInterpolation

/-! Quarter-order duality for a low test mode times one or two high factors. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {N : ℕ} {f g v w z : Grid N → ℂ} {B P U G L E : ℝ}

theorem cross_quarter (hP : 1 ≤ P) (hv : first v ≤ E) (hw : first w ≤ E)
    (hv' : second v*P^4 ≤ E) (hw' : second w*P^4 ≤ E) :
    P^2*(gridL1 (v*w) + gridModulus (1/4) (v*w)) ≤ 2*coeffCost*E^2 := by
  have ht := first_pos v
  have hp : 1 ≤ P^2 := one_le_pow₀ hP
  have hc := coeff_pos
  apply quarter hp
  · apply (mul_le_mul_of_nonneg_right (gridL1_mul v w) (by positivity : 0 ≤ (P^2)^4)).trans
    change second v * second w * (P^2)^4 ≤ _
    rw [show second v * second w * (P^2)^4 = second v*P^4*(second w*P^4) by ring,sq E]
    exact mul_le_mul hv' hw' (mul_nonneg (second_pos _) (by positivity)) (ht.trans hv)
  intro y
  have hh := gridL1_mul_shift zero_lt_one le_rfl y v w
  rw [rpow_one] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp))
  rw [sq E,← mul_assoc]
  exact mul_le_mul (mul_le_mul (by linarith [coeff_lower]) hv ht hc.le) hw (first_pos _)
    (mul_nonneg hc.le (ht.trans hv))

theorem cube_quarter (hP : 1 ≤ P) (hv : first v ≤ E) (hw : first w ≤ E)
    (hw' : second w*P^4 ≤ E) (hvw : second (v*w) ≤ E) (hww : second (w*w) ≤ E) :
    P*(gridL1 (v*w*w) + gridModulus (1/4) (v*w*w)) ≤ 2*coeffCost*E^2 := by
  have hE := (first_pos _).trans hv
  have hp : 1 ≤ P^8 := one_le_pow₀ hP
  apply quarter hP
  · apply (mul_le_mul_of_nonneg_right (gridL1_mul (v*w) w) (by positivity : 0 ≤ P^4)).trans
    rw [mul_assoc,sq]
    exact mul_le_mul hvw hw' (mul_nonneg (second_pos _) (by positivity)) hE
  intro y
  refine (shift_third v w y).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have h := coeff_pos
  apply le_trans _ (le_mul_of_one_le_right (by positivity) hp)
  have h₁ := mul_le_mul hvw hw (first_pos _) hE
  have h₂ := mul_le_mul hv hww (second_pos _) hE
  rw [sq E]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right coeff_lower (mul_nonneg hE hE)]

end Kawasaki.Energy

