import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The global fourth-order error estimate used for low Kac frequencies. -/
open Real Set
noncomputable section
namespace Kawasaki

theorem one_sub_cos_upper (x : ℝ) : 1 - cos x ≤ x^2/2 := by
  have hc : cos x = cos (x/2)^2 - sin (x/2)^2 := by
    rw [← cos_two_mul', mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [hc]
  linarith [sin_sq_add_cos_sq (x/2), sin_sq_le_sq (x := x/2)]

theorem sin_cubic_lower (x : ℝ) (hx : 0 ≤ x) : x - x^3/6 ≤ sin x := by
  let f := fun t : ℝ => sin t - t + t^3/6
  have hd (t : ℝ) : HasDerivAt f (cos t - 1 + t^2/2) t := by
    have h := ((hasDerivAt_sin t).sub (hasDerivAt_id' t)).add
      (((hasDerivAt_id' t).pow 3).div_const 6)
    convert h using 1
    norm_num
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg
    (fun t => (hd t).differentiableAt) (fun t => by
      rw [(hd t).deriv]; linarith [one_sub_cos_upper t])
  have h := hm hx
  simp only [f, sin_zero] at h
  linarith

theorem cos_fourth (x : ℝ) : |1 - cos x - x^2/2| ≤ |x|^4/24 := by
  let f := fun t : ℝ => 1 - cos t - t^2/2 + t^4/24
  have hd (t : ℝ) : HasDerivAt f (sin t - t + t^3/6) t := by
    have h := (((hasDerivAt_cos t).const_sub 1).sub
      (((hasDerivAt_id' t).pow 2).div_const 2)).add (((hasDerivAt_id' t).pow 4).div_const 24)
    convert h using 1
    norm_num
    ring
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t h => by rw [(hd t).deriv]; linarith [sin_cubic_lower t (interior_subset h)])
  have h := hm self_mem_Ici (mem_Ici.mpr (abs_nonneg x)) (abs_nonneg _)
  simp only [f, cos_zero, cos_abs, sq_abs] at h
  rw [abs_of_nonpos (sub_nonpos.mpr (one_sub_cos_upper x))]
  linarith

end Kawasaki

