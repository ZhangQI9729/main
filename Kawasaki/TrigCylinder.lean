import Kawasaki.FieldFisher

/-! Trigonometric cylinders are admissible for the real-valued IBP.
Their derivatives also cover a direction absent from the cylinder. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Chaos
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u r θ : ι → ℝ} {X : Ω → ι → ℝ} {g : ι → Ω → ℝ} {i : ι} {t : ℝ}

variable {j : ι → RealMode} {f f' : ℝ → ℝ}

def trig (f : ℝ → ℝ) (θ : ι → ℝ) (x : ι → ℝ) := f (linearForm θ x)

theorem trig_test (h : ∀ x, HasDerivAt f (f' x) x) (hb : ∀ x, |f x| ≤ 1)
    (hc : ∀ x, |f' x| ≤ 1) (hl : ∀ x y, |f' x-f' y| ≤ |x-y|) (θ : ι → ℝ) :
    Test (trig f θ) (1 + ‖linearForm θ‖ + ‖linearForm θ‖^2) := by
  let L := linearForm θ
  have hd (x) : HasFDerivAt (trig f θ) (f' (L x) • L) x :=
    (h _).comp_hasFDerivAt x L.hasFDerivAt
  have ht : fderiv ℝ (trig f θ) = fun x => f' (L x) • L := funext fun x => (hd x).fderiv
  have hh : Continuous f' := LipschitzWith.continuous (K := 1) (lipschitzWith_iff_dist_le_mul.mpr
    (fun x y => by simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hl x y))
  have hp := norm_nonneg L
  change Test _ (1 + ‖L‖ + ‖L‖^2)
  refine ⟨by positivity,fun x => (hd x).differentiableAt,?_,fun x => ?_,fun x => ?_,fun x y => ?_⟩
  · rw [ht]; exact (hh.comp L.continuous).smul continuous_const
  · rw [Real.norm_eq_abs]
    exact (hb _).trans (by nlinarith [sq_nonneg ‖L‖])
  · rw [ht,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left hp (hc _)).trans (by nlinarith [sq_nonneg ‖L‖])
  · simp only [ht]
    erw [← sub_smul (f' (L y)) (f' (L x)) L,norm_smul,Real.norm_eq_abs]
    have he := hl (L y) (L x)
    rw [← map_sub,← Real.norm_eq_abs (L _)] at he
    apply (mul_le_mul_of_nonneg_right (he.trans (L.le_opNorm _)) hp).trans
    nlinarith [norm_nonneg (y-x),mul_nonneg hp (norm_nonneg (y-x))]

theorem cos_test (θ : ι → ℝ) :
    Test (trig cos θ) (1 + ‖linearForm θ‖ + ‖linearForm θ‖^2) :=
  trig_test hasDerivAt_cos abs_cos_le_one (fun x => by simpa using abs_sin_le_one x)
    (fun x y => by rw [neg_sub_neg,abs_sub_comm]; exact abs_sin_sub_sin_le _ _) θ

theorem sin_test (θ : ι → ℝ) :
    Test (trig sin θ) (1 + ‖linearForm θ‖ + ‖linearForm θ‖^2) :=
  trig_test hasDerivAt_sin abs_sin_le_one abs_cos_le_one abs_cos_sub_cos_le θ

theorem trig_partial (h : ∀ x, HasDerivAt f (f' x) x) (θ : ι → ℝ) (x : ι → ℝ) (i : ι) :
    partialAt (trig f θ) i x = f' (linearForm θ x) * θ i := by
  classical
  have hd : HasFDerivAt (trig f θ) (f' (linearForm θ x) • linearForm θ) x :=
    (h _).comp_hasFDerivAt x (linearForm θ).hasFDerivAt
  rw [partialAt,hd.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,Pi.basisFun_apply]
  congr 1
  simp [form_apply,lin,Pi.single_apply]

theorem trig_derivative (h : ∀ x, HasDerivAt f (f' x) x) (θ : ι → ℝ) (x : Modes)
    (hj : Function.Injective j) (i : ι) :
    derivative j (j i) (trig f θ) x = f' (linearForm θ (x ∘ j)) * θ i := by
  classical
  simp [derivative,hj.eq_iff,trig_partial h]

end Kawasaki.Reversal
