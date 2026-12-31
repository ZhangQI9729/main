import Kawasaki.EnergySpacetime

/-! Translation control for a product of three H¹ factors. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v z w f g : Grid N → ℂ}
  {M ν A χ T C D B K L t s : ℝ}

theorem first_shift (f : Grid N → ℂ) (y : Grid N) : first (gridShift y f) = first f := by
  simp only [first,gridHSq,gridShift_dft,norm_mul,mode_norm,one_mul]

theorem second_first (f : Grid N → ℂ) : second f ≤ first f :=
  sqrt_le_sqrt (gridL2_le_sob zero_le_one f)

theorem three_l1 (f g w : Grid N → ℂ) :
    gridL1 (f*g*w) ≤ fourthCost * first f * first g * first w := by
  exact (gridL1_mul _ _).trans
    (mul_le_mul (fourth f g) (second_first w) (second_pos _)
      (mul_nonneg (mul_nonneg fourth_nn (first_pos _)) (first_pos _)))

theorem three_l1_shift (f g w : Grid N → ℂ) (y : Grid N) :
    gridL1 (gridShift y (f*g*w) - f*g*w) ≤
      ‖gridPoint y‖ * (6 * fourthCost * first f * first g * first w) := by
  have he : gridShift y (f*g*w) - f*g*w =
      gridShift y f * gridShift y g * (gridShift y w-w) +
      gridShift y f * w * (gridShift y g-g) + g*w*(gridShift y f-f) := by
    funext x
    simp only [gridShift,Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
    ring
  have hb (v u z : Grid N → ℂ) : gridL1 (v*u*(gridShift y z-z)) ≤
      fourthCost * first v * first u * (2*‖gridPoint y‖ * first z) :=
    (gridL1_mul _ _).trans (mul_le_mul (fourth _ _) (shift_second z y) (second_pos _)
      (mul_nonneg (mul_nonneg fourth_nn (first_pos _)) (first_pos _)))
  rw [he]
  apply (gridL1_add _ _).trans
  apply (add_le_add ((gridL1_add _ _).trans (add_le_add (hb _ _ _) (hb _ _ _))) (hb _ _ _)).trans_eq
  simp only [first_shift]; ring

theorem three_modulus (f g w : Grid N → ℂ) :
    gridL1 (f*g*w) + gridModulus 1 (f*g*w) ≤ 7 * fourthCost * first f * first g * first w := by
  have hu := first_pos f
  have hv := first_pos g
  have hw := first_pos w
  have hh := fourth_nn
  have hm := gridModulus_le (θ := 1) (f*g*w)
    (by positivity : 0 ≤ 6 * fourthCost * first f * first g * first w)
    (fun y _ => by rw [rpow_one]; exact three_l1_shift _ _ _ _)
  exact (add_le_add (three_l1 _ _ _) hm).trans_eq (by ring)

end Kawasaki.Energy

