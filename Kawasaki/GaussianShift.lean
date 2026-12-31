import Kawasaki.ProductChange

/-! Translation in one coordinate of the product Gaussian measure. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Quadratic
variable {J Ω : Type} [DecidableEq J] {u : J → ℝ} {i : J} {s t a b v : ℝ}
    {F G : (J → ℝ) → ℝ}

def shift (i : J) (t : ℝ) (x : J → ℝ) (j : J) := x j + if j = i then t else 0

@[simp] theorem shift_zero (i : J) (x : J → ℝ) : shift i 0 x = x := by
  ext; simp [shift]

@[simp] theorem shift_self (i : J) (t : ℝ) (x : J → ℝ) :
    shift i t x i = x i + t := by simp [shift]

theorem shift_other {j : J} (h : j ≠ i) (t : ℝ) (x : J → ℝ) :
    shift i t x j = x j := by simp [shift,h]

theorem shifts (i : J) (s t : ℝ) (x : J → ℝ) :
    shift i s (shift i t x) = shift i (s+t) x := by
  ext j
  by_cases hj : j = i <;> simp [shift,hj]
  ring

theorem shift_joint (i : J) :
    Measurable (fun z : (J → ℝ) × ℝ => shift i z.2 z.1) := by
  refine measurable_pi_lambda _ fun j => ?_
  by_cases h : j = i
  · subst j; simp only [shift_self]; fun_prop
  simp only [shift_other h]; fun_prop

theorem shift_meas (i : J) (t : ℝ) : Measurable (shift i t) := by
  refine measurable_pi_lambda _ fun j => ?_
  exact (measurable_pi_apply j).add measurable_const

def shiftFactor (v t x : ℝ) := exp ((x^2-(x-t)^2)/(2*v))

theorem factor_pos (v t x : ℝ) : 0 < shiftFactor v t x := exp_pos _

theorem factor_meas (v t : ℝ) : Measurable (shiftFactor v t) := by
  unfold shiftFactor; fun_prop

theorem real_shift (hv : 0 < v) (t : ℝ) :
    (law v).withDensity (fun x => ENNReal.ofReal (shiftFactor v t x)) =
      (law v).map (fun x => x+t) := by
  have ht := (Real.toNNReal_pos.mpr hv).ne'
  rw [law,gaussianReal_map_add_const,zero_add,gaussianReal_of_var_ne_zero _ ht,
    gaussianReal_of_var_ne_zero _ ht,
    ← withDensity_mul volume (measurable_gaussianPDF _ _) (factor_meas v t).ennreal_ofReal]
  apply congrArg (Measure.withDensity volume)
  funext x
  rw [Pi.mul_apply,gaussianPDF,gaussianPDF,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  simp only [gaussianPDFReal,shiftFactor,sub_zero,Real.coe_toNNReal _ hv.le,
    mul_assoc,← Real.exp_add]
  congr 3
  ring

theorem product_shift (hu : 0 < u i) (t : ℝ) :
    (product u).map (shift i t) =
      (product u).withDensity (fun x => ENNReal.ofReal (shiftFactor (u i) t (x i))) := by
  let f (j : J) (y : ℝ) := y + if j = i then t else 0
  let g (j : J) (y : ℝ) := if j = i then ENNReal.ofReal (shiftFactor (u i) t y) else 1
  have hf (j) : Measurable (f j) := measurable_id.add measurable_const
  have hg (j) : Measurable (g j) := by
    by_cases h : j = i
    · simp only [g,h,ite_true]; exact (factor_meas _ _).ennreal_ofReal
    simp [g,h]
  haveI : ∀ j, IsProbabilityMeasure ((law (u j)).map (f j)) := fun j =>
    Measure.isProbabilityMeasure_map (hf j).aemeasurable
  have hd (j) : (law (u j)).withDensity (g j) = (law (u j)).map (f j) := by
    by_cases h : j = i
    · subst j; simpa only [f,g,ite_true] using real_shift hu t
    simp [f,g,h]
  change (product u).map (fun x j => f j (x j)) = _
  rw [product,Measure.infinitePi_map_pi _ hf,finite_change hg hd
    (A := {i}) (fun j hj y => if_neg (by simpa using hj))]
  simp [g]

theorem shift_ac (hu : 0 < u i) (t : ℝ) : (product u).map (shift i t) ≪ product u := by
  rw [product_shift hu]; exact withDensity_absolutelyContinuous _ _

end Kawasaki.Reversal
