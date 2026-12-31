import Kawasaki.StableVariance
import Kawasaki.SpaceTime
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The scalar past kernel in L² of the full real time axis. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def decay (r t : ℝ) := (Iic t).indicator (fun x => exp (r*(x-t)))

theorem decay_meas (r t : ℝ) : Measurable (decay r t) :=
  (by fun_prop : Measurable (fun x => exp (r*(x-t)))).indicator measurableSet_Iic

theorem decay_product (r : ℝ) (hst : s ≤ t) :
    (fun x => decay r s x * decay r t x) =
      (Iic s).indicator (fun x => exp (2*r*x)*exp (-(r*(s+t)))) := by
  funext x
  by_cases hx : x ≤ s
  · simp only [decay,indicator_of_mem (mem_Iic.mpr hx),indicator_of_mem (mem_Iic.mpr (hx.trans hst)),
      ← exp_add]
    ring_nf
  · simp [decay,indicator_of_notMem (mt mem_Iic.mp hx)]

theorem decay_lp (hr : 0 < r) (t : ℝ) : MemLp (decay r t) 2 volume := by
  apply (memLp_two_iff_integrable_sq (decay_meas r t).aestronglyMeasurable).mpr
  simp only [sq]
  rw [decay_product r (le_refl t),integrable_indicator_iff measurableSet_Iic]
  exact (integrableOn_exp_mul_Iic (by positivity : 0 < 2*r) t).integrable.mul_const _

theorem decay_integral (hr : 0 < r) (hst : s ≤ t) :
    ∫ x, decay r s x * decay r t x = exp (-(r*(t-s))) / (2*r) := by
  rw [decay_product r hst,integral_indicator measurableSet_Iic,integral_mul_const,
    integral_exp_mul_Iic (by positivity : 0 < 2*r),div_mul_eq_mul_div,← exp_add]
  ring_nf

end Kawasaki.Convolution

