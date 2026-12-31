import Kawasaki.EnergyItoDensity

/-! Exponential integrability follows from normalization for the positive and negative shifts. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S A : Ω → ℝ} {K t u x y : ℝ}


theorem density_domination (ht : 0 ≤ t) (hy : y ≤ K) (x : ℝ) :
    exp (t*(|x|+y)) ≤ exp ((t+t^2/2)*K) * (itoDensity t x y + itoDensity (-t) x y) := by
  have hk := mul_le_mul_of_nonneg_left hy (show 0 ≤ t+t^2/2 by positivity)
  rw [mul_add (exp _)]
  rcases le_total x 0 with h|h
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (exp_pos _).le (itoDensity_pos _ _ _).le)
    rw [itoDensity,← exp_add,abs_of_nonpos h,exp_le_exp]
    linarith
  refine le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le (itoDensity_pos _ _ _).le) ?_
  rw [itoDensity,← exp_add,abs_of_nonneg h,exp_le_exp]
  linarith

structure NormalizedDensity (P : Measure Ω) (S A : Ω → ℝ) (K : ℝ) : Prop where
  ms : Measurable S
  ma : Measurable A
  bound : ∀ w, 0 ≤ A w ∧ A w ≤ K
  int : ∀ t, Integrable (fun w => itoDensity t (S w) (A w)) P
  mass : ∀ t, (∫ w, itoDensity t (S w) (A w) ∂P) = 1

namespace NormalizedDensity
variable (g : NormalizedDensity P S A K)
include g

theorem exponential (ht : 0 ≤ t) : Integrable (fun w => exp (t*(|S w|+A w))) P :=
  (((g.int t).add (g.int (-t))).const_mul (exp ((t+t^2/2)*K))).mono'
    ((measurable_const.mul (g.ms.abs.add g.ma)).exp.aestronglyMeasurable)
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact density_domination ht (g.bound w).2 (S w))

theorem first_meas (t : ℝ) : Measurable (fun w => densityFirst t (S w) (A w)) := by
  have := g.ms
  have := g.ma
  unfold densityFirst itoDensity
  fun_prop

theorem second_meas (t : ℝ) : Measurable (fun w => densitySecond t (S w) (A w)) := by
  have hS := g.ms
  have hA := g.ma
  unfold densitySecond itoDensity
  fun_prop

theorem first_int (ht : |t| ≤ 1) : Integrable (fun w => densityFirst t (S w) (A w)) P :=
  (g.exponential (by norm_num : (0:ℝ) ≤ 2)).mono' (g.first_meas t).aestronglyMeasurable
    (ae_of_all _ fun w => densityFirst_bound ht (g.bound w).1 _)

end NormalizedDensity

end Kawasaki.Energy

