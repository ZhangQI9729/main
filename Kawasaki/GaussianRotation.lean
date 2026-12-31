import Kawasaki.GaussianProduct
import Kawasaki.OUTransform
import Kawasaki.QuadraticProduct
/-! Sum and difference of two independent copies of a finite diagonal
Gaussian vector are independent with twice the variances. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology
noncomputable section
namespace Kawasaki.Chaos
variable {ι τ Ω : Type} [Fintype ι] {u : ι → ℝ} {m p : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v B : ℝ} {X : Ω → ℝ}

def doubled (u : ι → ℝ) (i : ι) := 2*u i

omit [Fintype ι] in
theorem double_nonneg (hv : ∀ i, 0 ≤ u i) (i : ι) : 0 ≤ doubled u i :=
  mul_nonneg (by norm_num) (hv i)

def turn (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : (E × E) →L[ℝ] (E × E) :=
  let a := ContinuousLinearMap.fst ℝ E E
  let b := ContinuousLinearMap.snd ℝ E E
  (a-b).prod (a+b)

theorem turn_left {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ (E × E)) (x : E) :
    L (turn E (x,0)) = L (x,0) + L (0,x) := by
  rw [← map_add]
  simp [turn]

theorem turn_right {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ (E × E)) (y : E) :
    L (turn E (0,y)) = L (0,y) - L (y,0) := by
  rw [← map_sub]
  simp [turn]

theorem rotation (hv : ∀ i, 0 ≤ u i) :
    MeasurePreserving (turn (ι → ℝ)) ((normalProduct u).prod (normalProduct u))
      ((normalProduct (doubled u)).prod (normalProduct (doubled u))) := by
  classical
  refine ⟨(turn _).continuous.measurable,?_⟩
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_map,charFunDual_prod,charFunDual_prod,
    normalProduct_transform hv,normalProduct_transform hv,
    normalProduct_transform (double_nonneg hv),normalProduct_transform (double_nonneg hv),
    ← Complex.exp_add,← Complex.exp_add,← add_div,← add_div,← neg_add,← neg_add,
    ← Complex.ofReal_add,← Complex.ofReal_add,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  congr 4
  apply Finset.sum_congr rfl
  intro i _
  simp only [dualCoeff,ContinuousLinearMap.coe_comp',Function.comp_apply,
    ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,turn_left,turn_right,doubled]
  ring

end Kawasaki.Chaos
