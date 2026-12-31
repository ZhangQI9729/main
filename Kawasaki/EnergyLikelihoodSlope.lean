import Kawasaki.EnergyExpectationSlope

/-! Local domination of the derivative of the shifted, weighted observable. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S A : Ω → ℝ} {K t u x y : ℝ}
variable {D : Set ℝ} {F : ℝ → Ω → ℝ} {G : Ω → ℝ} {L : ℝ}


theorem itoDensity_zero (x y : ℝ) : itoDensity 0 x y = 1 := by simp [itoDensity]

theorem itoDensity_diff (hh : |u| ≤ 1) (x : ℝ) (hy : 0 ≤ y) :
    |itoDensity u x y - 1| ≤ exp (2*(|x|+y))*|u| := by
  have he := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (itoDensity_deriv x y t).hasDerivWithinAt)
    (fun t ht => densityFirst_bound (abs_le.mpr ht) hy x)
    (show (0:ℝ) ∈ Icc (-1) 1 by simp) (show u ∈ Icc (-1) 1 from abs_le.mp hh)
  simpa only [itoDensity_zero,sub_zero,Real.norm_eq_abs] using he

theorem weighted_slope_bound {a b : ℝ} (hh : |u| ≤ 1) (x : ℝ) (hy : 0 ≤ y)
    (ha : |a| ≤ K) (hb : |a-b| ≤ |u| * L) :
    |itoDensity u x y * a - b| ≤ |u| * (exp (2*(|x|+y))*K + L) := by
  rw [show itoDensity u x y * a - b = (itoDensity u x y - 1)*a + (a-b) by ring,mul_add |u|]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ hb
  rw [abs_mul,mul_left_comm,← mul_assoc]
  exact mul_le_mul (itoDensity_diff hh x hy) ha (abs_nonneg _) (by positivity)

theorem weighted_slope_derivative {f : ℝ → ℝ} (x y : ℝ)
    (hf : HasDerivWithinAt f t D 0) :
    HasDerivWithinAt (fun u => itoDensity u x y * f u) (t - x*f 0) D 0 := by
  have he := (itoDensity_deriv x y 0).hasDerivWithinAt.mul hf
  convert he using 1
  rw [densityFirst,itoDensity_zero]
  ring

end Kawasaki.Energy

