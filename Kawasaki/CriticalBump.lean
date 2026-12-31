import Kawasaki.RadialIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Real.Pi.Bounds

/-! A smooth annulus with area at least 2π and mean squared radius exactly four. -/
open MeasureTheory Set Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {F : Plane → ℝ} {R a : ℝ}
open scoped Real
namespace CriticalProfile

def bump (t : ℝ) := Real.smoothTransition ((9-(t-4)^2)/8)

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem bump_zero {t : ℝ} (ht : 7 ≤ t) : bump t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem bump_symm (t : ℝ) : bump (8-t) = bump t := by
  unfold bump
  congr 1
  ring

theorem lower_mass : 1 ≤ ∫ x : Plane, bump (radiusSq x) := by
  have he : (∫ t in (3:ℝ)..5, bump t) = 2 := by
    calc
      _ = ∫ _ in (3:ℝ)..5, (1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (3:ℝ) ≤ 5)] at ht
        exact Real.smoothTransition.one_of_one_le (by nlinarith [ht.1,ht.2])
      _ = 2 := by norm_num
  have h := intervalIntegral.integral_mono_interval (μ := volume) (f := bump) (by norm_num : (0:ℝ) ≤ 3)
    (by norm_num : (3:ℝ) ≤ 5) (by norm_num : (5:ℝ) ≤ 8)
    (ae_of_all _ fun _ => Real.smoothTransition.nonneg _) (bump_smooth.continuous.intervalIntegrable _ _)
  rw [integral_disk bump_smooth.continuous (fun _ ht => bump_zero (by linarith))]
  nlinarith [Real.pi_gt_three]

theorem bump_moment :
    (∫ x : Plane, radiusSq x * bump (radiusSq x)) = 4 * ∫ x : Plane, bump (radiusSq x) := by
  have hf := bump_smooth.continuous
  have hg : Continuous (fun t : ℝ => t * bump t) := continuous_id.mul hf
  rw [integral_disk hg (fun t ht => by rw [bump_zero (by linarith : 7 ≤ t),mul_zero]),
    integral_disk hf (fun _ ht => bump_zero (by linarith))]
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 8)
    (fun t => t * bump t) 8
  simp only [sub_self,sub_zero,bump_symm,sub_mul] at h
  have hc : Continuous (fun t => 8 * bump t) := continuous_const.mul hf
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _),intervalIntegral.integral_const_mul] at h
  linarith [congrArg (π * ·) h]

end CriticalProfile

end Kawasaki

