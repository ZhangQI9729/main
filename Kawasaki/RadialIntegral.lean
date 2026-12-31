import Kawasaki.CriticalNormalization
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The squared Euclidean radius has constant area density on a planar annulus. -/
open MeasureTheory Set Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {F : Plane → ℝ} {R a : ℝ}
open scoped Real
namespace CriticalProfile

theorem polar (f : ℝ → ℝ) :
    (∫ x : Plane, f (radiusSq x)) = (∫ r in Ioi (0:ℝ), r * f (r^2)) * (2*π) := by
  have h : (∫ _ in Ioo (-π) π, (1:ℝ)) = 2*π := by
    simp only [integral_const,MeasurableSet.univ,measureReal_restrict_apply,
      univ_inter,smul_eq_mul,mul_one,volume_real_Ioo_of_le (by linarith [pi_pos] : -π ≤ π)]
    ring
  rw [← h,← setIntegral_prod_mul,← integral_comp_polarCoord_symm]
  congr with p : 1
  simp only [polarCoord_symm_apply,radiusSq,mul_one,smul_eq_mul,mul_pow,← mul_add,
    Real.cos_sq_add_sin_sq]

theorem integral_disk {f : ℝ → ℝ} (hf : Continuous f) (hs : ∀ u, 8 < u → f u = 0) :
    (∫ x : Plane, f (radiusSq x)) = π * ∫ u in (0:ℝ)..8, f u := by
  have hder (x : ℝ) : HasDerivAt (fun r : ℝ => r^2) (2*x) x := by
    simpa using (hasDerivAt_id' x).pow 2
  have hu := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := √8)
    (fun x _ => hder x) (by fun_prop) hf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8),zero_pow (by decide : 2 ≠ 0)] at hu
  have he : (∫ r in Ioi (0:ℝ), r * f (r^2)) = ∫ r in (0:ℝ)..√8, r * f (r^2) := by
    rw [intervalIntegral.integral_of_le (Real.sqrt_nonneg _)]
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    rintro r ⟨hr,hr'⟩
    have hh : √8 < r := lt_of_not_ge (fun h => hr' ⟨hr,h⟩)
    rw [hs _ (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8),Real.sqrt_nonneg 8]),mul_zero]
  have hh : (∫ u in (0:ℝ)..8, f u) = 2 * ∫ r in (0:ℝ)..√8, r * f (r^2) := by
    rw [← hu,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [Function.comp_apply]
    ring
  rw [polar,he,hh]
  ring

end CriticalProfile

end Kawasaki

