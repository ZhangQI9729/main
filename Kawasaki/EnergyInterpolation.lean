import Kawasaki.EnergyTranslation

/-! A free scale P separates low and high spatial frequencies. In applications
the eighth power of P pays for the H¹ norm of the sum of the two remainders. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {N : ℕ} {f g v w z : Grid N → ℂ} {B P U G L E : ℝ}

def coeffCost := 6+2*fourthCost

theorem coeff_lower : 6 ≤ coeffCost :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) fourth_nn)

theorem coeff_pos : 0 < coeffCost := lt_of_lt_of_le (by norm_num) coeff_lower

theorem quarter (hP : 1 ≤ P)
    (he : gridL1 f * P^4 ≤ E^2)
    (hs : ∀ y, gridL1 (gridShift y f - f) ≤ ‖gridPoint y‖ * (coeffCost*E^2*P^8)) :
    P*(gridL1 f + gridModulus (1/4) f) ≤ 2*coeffCost*E^2 := by
  have hp := zero_lt_one.trans_le hP
  have h := coeff_pos
  have hf : 2 * gridL1 f ≤ coeffCost*E^2/P^4 := by
    rw [le_div_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul (by linarith [coeff_lower]) he
      (mul_nonneg (gridL1_nonneg _) (by positivity)) h.le
  have hu : gridModulus (1/4) f ≤ coeffCost*E^2/P := by
    apply quarter_bound (by positivity) (by positivity) hf hs
    exact le_of_eq (by field_simp)
  rw [le_div_iff₀ hp,mul_comm] at hu
  have hv : P*gridL1 f ≤ coeffCost*E^2 :=
    (mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_left (le_self_pow₀ hP (by norm_num : (4:ℕ) ≠ 0))
      (gridL1_nonneg _)).trans (he.trans (le_mul_of_one_le_left (sq_nonneg _)
        (by linarith [coeff_lower]))))
  rw [mul_add]; linarith

theorem dual_square (hP : 1 ≤ P) (hw : first w ≤ E) (he : second w * P^4 ≤ E) :
    P^2 * (gridL1 (w*w) + gridModulus (1/4) (w*w)) ≤ 2*coeffCost*E^2 := by
  have hi := first_pos w
  have h := coeff_pos
  have hp : 1 ≤ P^2 := one_le_pow₀ hP
  apply quarter hp
  · apply (mul_le_mul_of_nonneg_right (gridL1_mul w w) (by positivity : 0 ≤ (P^2)^4)).trans
    change second w * second w * (P^2)^4 ≤ _
    rw [show second w * second w * (P^2)^4 = (second w*P^4)^2 by ring]
    exact pow_le_pow_left₀ (mul_nonneg (second_pos _) (by positivity)) he 2
  intro y
  have ht := gridL1_mul_shift zero_lt_one le_rfl y w w
  rw [rpow_one] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp))
  rw [sq E,← mul_assoc]
  exact mul_le_mul (mul_le_mul (by linarith [coeff_lower]) hw hi h.le) hw hi
    (mul_nonneg h.le (hi.trans hw))

theorem dual_third (hP : 1 ≤ P) (hw : first w ≤ E) (he : second w * P^4 ≤ E)
    (hvw : second (v*w) ≤ E) (hv : v = w ∨ first v ≤ P^8) :
    P*(gridL1 (v*w*w) + gridModulus (1/4) (v*w*w)) ≤ 2*coeffCost*E^2 := by
  have hi := first_pos w
  have hE := hi.trans hw
  have hp : 1 ≤ P^8 := one_le_pow₀ hP
  apply quarter hP
  · apply (mul_le_mul_of_nonneg_right (gridL1_mul (v*w) w) (by positivity : 0 ≤ P^4)).trans
    rw [mul_assoc,sq]
    exact mul_le_mul hvw he (mul_nonneg (second_pos _) (by positivity)) hE
  intro y
  apply (shift_third v w y).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h₁ : second (v*w)*first w ≤ E^2*P^8 :=
    (mul_le_mul hvw hw hi hE).trans (by rw [← sq]; exact le_mul_of_one_le_right (sq_nonneg _) hp)
  have h₂ : first v * second (w*w) ≤ (1+fourthCost)*E^2*P^8 := by
    rcases hv with rfl|hv
    · rw [mul_comm (first v)]
      exact h₁.trans (by rw [mul_assoc (1+_)]; exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right fourth_nn))
    have hu := fourth_nn
    apply (mul_le_mul hv (fourth w w) (second_pos _) (by positivity)).trans
    rw [mul_comm (P^8),sq E,← mul_assoc (1+fourthCost)]
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  unfold coeffCost
  linarith

end Kawasaki.Energy

