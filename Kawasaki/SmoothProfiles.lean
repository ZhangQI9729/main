import Kawasaki.AnnulusGeometry
import Kawasaki.Dyadic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Construction of the auxiliary annular density in §5, and a
concrete admissible smooth cutoff for the function spaces. -/
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace Kawasaki

theorem annulus_exists : ∃ P, AnnularProfile P ∧ ContDiff ℝ ∞ P := by
  let R := fun x : Plane => x.1^2 + x.2^2
  let f := fun x : Plane => expNegInvGlue (R x - 3/2) * expNegInvGlue (7/2 - R x)
  have hr : ContDiff ℝ ∞ R := by unfold R; fun_prop
  have hf : ContDiff ℝ ∞ f :=
    (expNegInvGlue.contDiff.comp (hr.sub contDiff_const)).mul
      (expNegInvGlue.contDiff.comp (contDiff_const.sub hr))
  have hs (x) (hx : f x ≠ 0) : 1 < R x ∧ R x ≤ 2^2 := by
    simp only [f,ne_eq,mul_eq_zero,expNegInvGlue.zero_iff_nonpos,not_or,not_le] at hx
    constructor <;> linarith
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Plane) 2)
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    simpa only [abs_of_pos (show (0:ℝ) < 2 by norm_num)] using
      box_of_disk (R := 2) (x := x) (hs x hx).2
  have h0 : 0 ≤ f := fun _ => mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
  have hx : f (1,1) ≠ 0 := by norm_num [f,R]
  have hi : 0 < ∫ x, f x :=
    hf.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc h0 hx
  let P := fun x => f x / (∫ u, f u)
  have hp : ContDiff ℝ ∞ P := hf.div_const _
  refine ⟨P,⟨⟨hp.continuous,fun x => div_nonneg (h0 x) hi.le,?_,?_,?_⟩,?_⟩,hp⟩
  · intro x y eq
    simp only [P,f,show R x = R y from eq]
  · exact fun x h => (hs x (left_ne_zero_of_mul (by simpa only [div_eq_mul_inv] using h))).2
  · rw [show P = (fun x => f x / (∫ u, f u)) from rfl,integral_div,div_self hi.ne']
  · exact fun x h => (hs x (left_ne_zero_of_mul (by simpa only [div_eq_mul_inv] using h))).1

theorem smooth_cutoff_exists : ∃ ρ, Cutoff ρ := by
  let ρ := fun x : Plane => Real.smoothTransition ((4 - (x.1^2+x.2^2))/3)
  refine ⟨ρ,Real.smoothTransition.contDiff.comp (by fun_prop),
    fun _ => Real.smoothTransition.nonneg _,?_,?_,?_⟩
  · exact fun x y h => Real.smoothTransition.monotone (by linarith)
  · exact fun x h => Real.smoothTransition.one_of_one_le (by linarith)
  · exact fun x h => Real.smoothTransition.zero_of_nonpos (by linarith)

end Kawasaki
