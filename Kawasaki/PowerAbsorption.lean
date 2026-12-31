import Kawasaki.PowerTaylor

/-! Pointwise absorption of the predictable-variation term.
At p = 2 this uses the convention 0^0 = 1. -/
open Real
noncomputable section
namespace Kawasaki
variable {p x k V H : ℝ}

def jumpCost (p : ℝ) := 4^p * taylorCost p

theorem jumpCost_pos (hp : 2 ≤ p) : 0 < jumpCost p :=
  mul_pos (by positivity) (taylorCost_pos hp)

theorem square_absorb (hp : 2 ≤ p) (hx : 0 ≤ x) (hk : 0 ≤ k) (hv : 0 ≤ V) :
    k * (x^(p-2)*V) ≤ x^p/2 + (2*k)^(p/2) * V^(p/2) := by
  rw [← Real.mul_rpow (by positivity : 0 ≤ 2*k) hv]
  rcases le_total (2*k*V) (x^2) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [power_step hx hp]
    linarith only [mul_le_mul_of_nonneg_left h (rpow_nonneg hx (p-2))]
  apply le_add_of_nonneg_of_le (by positivity)
  have he : x^(p-2) = (x^2)^((p-2)/2) := by
    rw [← rpow_natCast_mul hx,Nat.cast_ofNat,show (2:ℝ)*((p-2)/2) = p-2 by ring]
  have hh := rpow_le_rpow (sq_nonneg _) h (by linarith : 0 ≤ (p-2)/2)
  rw [he,rpow_step (show 0 ≤ 2*k*V by positivity) (by linarith : 0 < p/2),
    show p/2-1 = (p-2)/2 by ring]
  have hh' := mul_le_mul_of_nonneg_left hh (mul_nonneg hk hv)
  linarith only [hh',mul_nonneg (mul_nonneg hk hv)
    (rpow_nonneg (show 0 ≤ 2*k*V by positivity) ((p-2)/2))]

theorem jump_absorb (hp : 2 ≤ p) (hx : 0 ≤ x) (hv : 0 ≤ V) {R : ℝ}
    (hr : R ≤ taylorCost p * (x^(p-2)*V+H)) :
    4^p*R ≤ x^p/2 + (2*jumpCost p)^(p/2)*V^(p/2) + jumpCost p*H := by
  apply (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (4:ℝ)^p)).trans
  rw [← mul_assoc,← jumpCost,mul_add]
  exact add_le_add (square_absorb hp hx (jumpCost_pos hp).le hv) le_rfl

end Kawasaki

