import Kawasaki.LevyGaussian

/-! A product Gaussian law characterized by the linear images.
The finite coordinate set may also be empty. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Kawasaki
variable {ι : Type} [Fintype ι]

theorem realDual_transform (μ : Measure ℝ) (L : StrongDual ℝ ℝ) :
    charFunDual μ L = charFun μ (L 1) := by
  rw [charFunDual_apply,charFun_apply_real]
  congr 1
  funext x
  rw [show L x = L 1 * x by simpa [smul_eq_mul,mul_comm] using L.map_smul x (1:ℝ),
    Complex.ofReal_mul]

def dualCoeff [DecidableEq ι] (L : StrongDual ℝ (ι → ℝ)) (i : ι) :=
  (L.comp (ContinuousLinearMap.single ℝ (fun _ => ℝ) i)) 1

theorem dualCoeff_apply [DecidableEq ι] (L : StrongDual ℝ (ι → ℝ)) (x : ι → ℝ) :
    ∑ i, dualCoeff L i * x i = L x := by
  conv_rhs => rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ => ℝ) L x]
  apply Finset.sum_congr rfl
  intro i _
  let f := L.comp (ContinuousLinearMap.single ℝ (fun _ => ℝ) i)
  simpa [smul_eq_mul,mul_comm,dualCoeff,f] using (f.map_smul (x i) (1:ℝ)).symm

def normalProduct (v : ι → ℝ) := Measure.pi (fun i => gaussianReal 0 (v i).toNNReal)

instance normalProduct_prob (v : ι → ℝ) : IsProbabilityMeasure (normalProduct v) := by
  unfold normalProduct; infer_instance

theorem normalProduct_transform [DecidableEq ι] {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual (normalProduct v) L =
      Complex.exp (-((∑ i, dualCoeff L i ^ 2 * v i : ℝ):ℂ) / 2) := by
  rw [normalProduct,charFunDual_pi,Complex.ofReal_sum,← Finset.sum_neg_distrib,
    Finset.sum_div,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [realDual_transform,charFun_gaussianReal,Real.coe_toNNReal _ (hv i)]
  unfold dualCoeff
  push_cast
  congr 1
  ring

end Kawasaki
