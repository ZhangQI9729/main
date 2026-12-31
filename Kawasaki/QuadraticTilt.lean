import Kawasaki.StableMarginal

/-! §7 p:gaussian-identification. A normalized quadratic exponential
changes the inverse variance by an additive constant. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Quadratic
variable {ι Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r v w p q C c : ℝ} {a d ν A M : ℝ}

def correction (x : ℝ) := (-x-log (1-x))/2

def logRatio (w r x : ℝ) := r/2*(x^2-w)-correction (r*w)

def ratio (w r x : ℝ) := ENNReal.ofReal (exp (logRatio w r x))

theorem ratio_meas (w r : ℝ) : Measurable (ratio w r) := by
  unfold ratio logRatio
  fun_prop

theorem logRatio_eq (w r x : ℝ) :
    logRatio w r x = log (1-r*w)/2+r*x^2/2 := by unfold logRatio correction; ring

theorem correction_nonneg (h : r < 1) : 0 ≤ correction r := by
  unfold correction
  linarith [log_le_sub_one_of_pos (sub_pos.mpr h)]

theorem correction_le (hc : 0 < c) (h : c ≤ 1-r) :
    correction r ≤ r^2/(2*c) := by
  have hp := hc.trans_le h
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hh
  apply le_trans _ (div_le_div_of_nonneg_left (sq_nonneg r) (by positivity)
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)))
  unfold correction
  rw [le_div_iff₀ (by positivity)]
  have hm := mul_le_mul_of_nonneg_right hh hp.le
  rw [sub_mul,inv_mul_cancel₀ hp.ne'] at hm
  linarith

def law (w : ℝ) := gaussianReal 0 w.toNNReal

instance law_prob (w : ℝ) : IsProbabilityMeasure (law w) := by unfold law; infer_instance

theorem law_eq (hw : 0 < w) : law w = volume.withDensity (gaussianPDF 0 w.toNNReal) :=
  gaussianReal_of_var_ne_zero _ (Real.toNNReal_pos.mpr hw).ne'

theorem pdf_eq (hw : 0 < w) (hr : r*w < 1) (x : ℝ) :
    gaussianPDFReal 0 (w/(1-r*w)).toNNReal x =
      gaussianPDFReal 0 w.toNNReal x * exp (logRatio w r x) := by
  have hh := sub_pos.mpr hr
  have hv := div_pos hw hh
  rw [gaussianPDFReal,gaussianPDFReal,Real.coe_toNNReal _ hv.le,Real.coe_toNNReal _ hw.le,
    sub_zero,logRatio_eq,exp_add,exp_half,exp_log hh,← mul_div_assoc (2*π),
    sqrt_div (by positivity)]
  have he : -(x^2)/(2*(w/(1-r*w))) = -(x^2)/(2*w) + r*x^2/2 := by field_simp; ring
  rw [he,exp_add,inv_div]
  have hp : 0 < √(2*π*w) := by positivity
  field_simp

theorem tilt (hw : 0 < w) (hr : r*w < 1) :
    (law w).withDensity (ratio w r) = law (w/(1-r*w)) := by
  rw [law_eq hw,law_eq (div_pos hw (sub_pos.mpr hr)),
    ← withDensity_mul volume (measurable_gaussianPDF _ _) (ratio_meas _ _)]
  apply congrArg (Measure.withDensity volume)
  funext x
  rw [Pi.mul_apply,gaussianPDF,gaussianPDF,pdf_eq hw hr,
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  rfl

end Kawasaki.Quadratic
