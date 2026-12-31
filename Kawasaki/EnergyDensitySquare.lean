import Kawasaki.EnergyWeightedLimit

/-! The square of a likelihood is controlled by the density of the doubled shift. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S A : Ω → ℝ} {K t u x y : ℝ}


theorem itoDensity_square (u x y : ℝ) :
    itoDensity u x y ^ 2 = exp (u^2*y) * itoDensity (2*u) x y := by
  rw [sq,itoDensity,itoDensity,← exp_add,← exp_add]
  congr 1
  ring

theorem NormalizedDensity.square [IsProbabilityMeasure P]
    (g : NormalizedDensity P S A K) (u : ℝ) :
    Integrable (fun w => itoDensity u (S w) (A w)^2) P ∧
      (∫ w, itoDensity u (S w) (A w)^2 ∂P) ≤ exp (u^2*K) := by
  have he (w) : itoDensity u (S w) (A w)^2 ≤ exp (u^2*K) * itoDensity (2*u) (S w) (A w) := by
    rw [itoDensity_square]
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (g.bound w).2 (sq_nonneg _)))
      (itoDensity_pos _ _ _).le
  have hu := (g.int (2*u)).const_mul (exp (u^2*K))
  have hi := hu.mono' ((g.int u).aestronglyMeasurable.pow 2) (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact he w)
  refine ⟨hi,(integral_mono hi hu he).trans_eq ?_⟩
  rw [integral_const_mul,g.mass, mul_one]

theorem itoDensity_cont (u : ℝ) : Continuous (fun p : ℝ × ℝ => itoDensity u p.1 p.2) := by
  unfold itoDensity
  fun_prop

end Kawasaki.Energy

