import Kawasaki.StableMaximum

/-! Paying the polynomial cost of the observation window by a high
moment, and the logarithmic spectral loss by strict inequalities. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {size : ℕ → ℕ} {b d ρ ζ : ℝ} {j p : ℕ}

theorem tail_price (hn : Tendsto size atTop atTop) (hρ : ρ < 2) (c : ℝ) :
    ∀ᶠ n in atTop, remoteTailCost c * mesh (size n)^2 ≤ mesh (size n)^ρ := by
  have h := ((mesh_pow (sub_pos.mpr hρ)).comp hn).const_mul (remoteTailCost c)
  rw [mul_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with n hu
  have he := mesh_pos (size n)
  simp only [Function.comp_apply,rpow_sub he,rpow_two,← mul_div_assoc] at hu
  exact (div_le_one (by positivity)).mp hu

theorem drive_price (hn : Tendsto size atTop atTop)
    (h₁ : ρ + 6*ζ < 4*b-2) (h₂ : ρ + 6*ζ < b) (B d : ℝ) :
    ∀ᶠ n in atTop, 6*B*width (size n)*driveCost B*
      driveScale (fluctScale d b (mesh (size n))) (amplitude d b (mesh (size n))) ≤
        mesh (size n)^ρ*(mesh (size n)^(2*ζ))^3 := by
  have h := ((scaled_width hn (sub_pos.mpr h₁)).const_mul (6*B*driveCost B*d^4)).add
    ((scaled_width hn (sub_pos.mpr h₂)).const_mul (6*B*driveCost B*d))
  rw [mul_zero,mul_zero,add_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with n hu
  have he := mesh_pos (size n)
  simp only [rpow_sub he (4*b-2),rpow_sub he b] at hu
  rw [driveScale,fluct_amplitude he,amplitude,← rpow_mul_natCast he.le,
    show 2*ζ*(↑(3:ℕ):ℝ) = 6*ζ by push_cast; ring,← rpow_add he]
  rw [← div_le_one (by positivity : 0 < mesh (size n)^(ρ+6*ζ))]
  exact le_trans (le_of_eq (by ring)) hu

theorem exit_price (hn : Tendsto size atTop atTop) (hj : 6 < ζ*j) (C : ℝ) :
    ∀ᶠ n in atTop,
      (mesh (size n)^(2*ζ))^j*((1+exitCost (size n)*(1+Fintype.card (Grid (size n))))*
        (C*(mesh (size n)^(-ζ))^j)) ≤ 1 := by
  have h := (((mesh_pow (show 0 < ζ*j by linarith)).comp hn).const_mul C).add
    ((((mesh_pow (show 0 < ζ*j-4 by linarith)).comp hn).add
      ((mesh_pow (show 0 < ζ*j-6 by linarith)).comp hn)).const_mul (C/auxFloor))
  rw [mul_zero,add_zero,mul_zero,add_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with n hu
  have he := mesh_pos (size n)
  simp only [Function.comp_apply,rpow_sub he,
    show (4:ℝ) = ↑(4:ℕ) from by norm_num,show (6:ℝ) = ↑(6:ℕ) from by norm_num,rpow_natCast] at hu
  rw [exitCost,mesh_card,← rpow_mul_natCast he.le,← rpow_mul_natCast he.le,
    show 2*ζ*(j:ℝ) = ζ*j+ζ*j by ring,rpow_add he,neg_mul,rpow_neg he.le]
  have hf := auxFloor_pos
  exact le_trans (le_of_eq (by field_simp)) hu

end Kawasaki.Auxiliary
