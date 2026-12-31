import Kawasaki.EnergyLocalizer

/-! Localized direction of a norm. Concavity of the tangent after a decreasing cutoff orders the two traces. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
namespace Kawasaki.Energy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y v w : E}
  {f g : ℝ → E} {a b c r u : ℝ} {S : Set ℝ}


def localDirection (S : Set ℝ) (r : ℝ) (x v : E) :=
  deriv (localizer r) ‖x‖ * normDirection S x v

theorem localDirection_le (hr : 0 < r) (x v : E) :
    localDirection (Ioi 0) r x v ≤ localDirection (Iio 0) r x v :=
  mul_le_mul_of_nonpos_left (normDirection_le x v) (localizer_antitone hr).deriv_nonpos

theorem localDirection_deriv (hf : HasDerivAt f v 0) (he : f 0 = x)
    (hS : S = Ioi 0 ∨ S = Iio 0) (r : ℝ) :
    HasDerivWithinAt (fun t => localizer r ‖f t‖) (localDirection S r x v) S 0 := by
  have h := ((localizer_diff r ‖f 0‖).hasDerivAt).comp_hasDerivWithinAt 0
    (norm_curve_deriv hf he hS)
  rw [he] at h
  exact h

theorem localDirection_bound (hr : 0 < r) (x v : E) (hS : S = Ioi 0 ∨ S = Iio 0) :
    |localDirection S r x v| ≤ localizerCost hr * ‖v‖ := by
  rw [localDirection,abs_mul]
  exact mul_le_mul ((localizer_bound hr).choose_spec.2 _) (normDirection_bound x v hS)
    (abs_nonneg _) (localizerCost_pos hr).le

theorem localDirection_zero (hr : 0 < r) (h : 2*r < ‖x‖) (v : E) (S : Set ℝ) :
    localDirection S r x v = 0 := by
  rw [localDirection,localizer_flat hr (Or.inr h),zero_mul]

theorem localDirection_cont (hr : 0 < r) (x : E) (hS : S = Ioi 0 ∨ S = Iio 0) :
    Continuous (localDirection S r x) := by
  refine LipschitzWith.continuous (K := ⟨localizerCost hr,(localizerCost_pos hr).le⟩) ?_
  rw [lipschitzWith_iff_norm_sub_le]
  intro v w
  rw [localDirection,localDirection,← mul_sub,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul ((localizer_bound hr).choose_spec.2 _) (normDirection_sub x v w hS)
    (abs_nonneg _) (localizerCost_pos hr).le

end Kawasaki.Energy

