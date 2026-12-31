import Kawasaki.OURecovery

/-! Existence for a fixed continuous forcing, by variation of constants. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.OU
variable {T c x s t : ℝ} {M : ℝ → ℝ}

def residual (M : ℝ → ℝ) (c x t : ℝ) :=
  exp (-c*t)*(x-∫ s in (0:ℝ)..t, c*exp (c*s)*M s)

def forced (M : ℝ → ℝ) (c x t : ℝ) := residual M c x t + M t

theorem residual_deriv (hm : Continuous M) (c x t : ℝ) :
    HasDerivAt (residual M c x) (-c * forced M c x t) t := by
  have hf : Continuous (fun s => c*exp (c*s)*M s) := by fun_prop
  have hu := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable (μ := volume) (0:ℝ) t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  convert (((hasDerivAt_id' t).const_mul (-c)).exp.mul (hu.const_sub x)) using 1
  unfold forced residual
  have he : exp (-c*t)*exp (c*t) = 1 := by rw [neg_mul,← exp_add,neg_add_cancel,exp_zero]
  linear_combination c*M t*he

theorem forced_cont (hm : Continuous M) (c x : ℝ) : Continuous (forced M c x) :=
  (continuous_iff_continuousAt.mpr fun t => (residual_deriv hm c x t).continuousAt).add hm

theorem forced_zero (h0 : M 0 = 0) (c x : ℝ) : forced M c x 0 = x := by
  simp [forced,residual,h0]

theorem forced_eq (hm : Continuous M) (h0 : M 0 = 0) (c x T : ℝ) :
    Equation (forced M c x) M c T := by
  intro r _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => residual_deriv hm c x t)
    ((continuous_const.mul (forced_cont hm c x)).intervalIntegrable (μ := volume) (0:ℝ) r)
  rw [intervalIntegral.integral_const_mul] at he
  rw [show forced M c x r = residual M c x r + M r from rfl,
    show forced M c x 0 = residual M c x 0 + M 0 from rfl,h0]
  linarith

end Kawasaki.OU

