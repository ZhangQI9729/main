import Kawasaki.EnergyPredictableShift
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Derivatives and local exponential majorants of the predictable likelihood. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S A : Ω → ℝ} {K t u x y : ℝ}


def densityFirst (t x y : ℝ) := itoDensity t x y * (-x - t*y)
def densitySecond (t x y : ℝ) := itoDensity t x y * ((-x - t*y)^2 - y)

theorem itoDensity_deriv (x y t : ℝ) :
    HasDerivAt (fun u => itoDensity u x y) (densityFirst t x y) t := by
  have h := ((((hasDerivAt_id' t).neg).mul_const x).sub
    (((hasDerivAt_pow 2 t).mul_const y).div_const 2)).exp
  unfold densityFirst itoDensity
  convert h using 1
  simp only [Pi.sub_apply,Pi.neg_apply]
  ring

theorem densityFirst_deriv (x y t : ℝ) :
    HasDerivAt (fun u => densityFirst u x y) (densitySecond t x y) t := by
  have h := (itoDensity_deriv x y t).mul (((hasDerivAt_id' t).mul_const y).const_sub (-x))
  convert h using 1
  unfold densitySecond densityFirst
  ring

theorem itoDensity_envelope (ht : |t| ≤ 1) (hy : 0 ≤ y) (x : ℝ) :
    itoDensity t x y ≤ exp (|x|+y) ∧ |(-x - t*y)| ≤ |x|+y := by
  constructor
  · apply exp_le_exp.mpr
    have hh : -t*x ≤ |x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_neg]
      exact mul_le_of_le_one_left (abs_nonneg _) ht
    linarith [mul_nonneg (sq_nonneg t) hy]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg,abs_mul,abs_of_nonneg hy]
  exact add_le_add le_rfl (mul_le_of_le_one_left hy ht)

theorem densityFirst_bound (ht : |t| ≤ 1) (hy : 0 ≤ y) (x : ℝ) :
    ‖densityFirst t x y‖ ≤ exp (2*(|x|+y)) := by
  rw [densityFirst,Real.norm_eq_abs,abs_mul,abs_of_pos (itoDensity_pos _ _ _),two_mul,exp_add]
  obtain ⟨ha,hb⟩ := itoDensity_envelope ht hy x
  exact mul_le_mul ha (hb.trans (by linarith [add_one_le_exp (|x|+y)])) (abs_nonneg _) (exp_pos _).le

theorem densitySecond_bound (ht : |t| ≤ 1) (hy : 0 ≤ y) (x : ℝ) :
    ‖densitySecond t x y‖ ≤ 2*exp (3*(|x|+y)) := by
  let z := |x|+y
  have hz : 0 ≤ z := by unfold z; positivity
  have he : z ≤ exp z := by linarith [add_one_le_exp z]
  obtain ⟨ha,hb⟩ := itoDensity_envelope ht hy x
  have hc : |(-x - t*y)^2 - y| ≤ exp z ^ 2 + exp z ^ 2 := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb.trans he) _
    rw [abs_of_nonneg hy]
    exact (show y ≤ z by unfold z; simp).trans
      (he.trans (by nlinarith [add_one_le_exp z]))
  rw [densitySecond,Real.norm_eq_abs,abs_mul,abs_of_pos (itoDensity_pos _ _ _)]
  refine (mul_le_mul ha hc (abs_nonneg _) (exp_pos _).le).trans_eq ?_
  change exp z * _ = 2*exp (3*z)
  rw [show 3*z = z+(z+z) by ring,exp_add z (z+z),exp_add z z]
  ring

end Kawasaki.Energy

