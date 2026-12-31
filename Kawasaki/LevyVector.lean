import Kawasaki.GaussianProduct
import Kawasaki.DiagonalBracket

/-! Conditional product normality of every finite set of coordinates.
This is the vector version of the Lévy characterization on [0,T]. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
open ProbabilityTheory
variable {ι J : Type} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}

theorem ConditionalLaw.of_linear [Fintype ι] {X : W → ι → ℝ} (hx : Measurable X)
    (hv : ∀ i, 0 ≤ v i)
    (h : ∀ u : ι → ℝ, ConditionalLaw P (𝓕 a) (fun w => ∑ i, u i * X w i)
      (gaussianReal 0 (∑ i, u i^2 * v i).toNNReal)) :
    ConditionalLaw P (𝓕 a) X (normalProduct v) where
  meas := hx
  restrict A hA := by
    classical
    haveI : IsFiniteMeasure (P A • normalProduct v) :=
      ⟨by simp [Measure.smul_apply,measure_lt_top]⟩
    apply Measure.ext_of_charFunDual
    funext L
    have he := (h (dualCoeff L)).restrict A hA
    simp_rw [dualCoeff_apply] at he
    have hm := congrArg (fun μ : Measure ℝ => charFun μ 1) he
    simp only [charFun_apply_real,Complex.ofReal_one,one_mul] at hm
    rw [integral_map (show Measurable (fun w => L (X w)) from L.continuous.measurable.comp hx).aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((x:ℂ)*Complex.I)) _),
      integral_smul_measure] at hm
    have hz (r : ℝ) : (∫ x, Complex.exp ((x:ℂ)*Complex.I) ∂gaussianReal 0 r.toNNReal) =
        Complex.exp (-((r.toNNReal:ℝ):ℂ) / 2) := by
      simpa [charFun_apply_real,neg_div] using (charFun_gaussianReal (μ := 0)
        (v := r.toNNReal) 1)
    rw [hz,Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ =>
      mul_nonneg (sq_nonneg _) (hv i))] at hm
    rw [charFunDual_apply,integral_map hx.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ι → ℝ => Complex.exp ((L x:ℂ)*Complex.I)) _),
      charFunDual_apply,integral_smul_measure,← charFunDual_apply,normalProduct_transform hv]
    exact hm

namespace DiagonalBracket
variable (h : DiagonalBracket P 𝓕 T B v) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
include h ha hab hb

theorem gaussian [Fintype ι] :
    ConditionalLaw P (𝓕 a) (jointInc B a b) (normalProduct fun i => (b-a)*v i) := by
  apply ConditionalLaw.of_linear
  · exact measurable_pi_lambda _ fun i =>
      ((h.diag i).left.mart.inc_meas ha hab hb).mono (𝓕.le _) le_rfl
  · intro i
    rw [← (h.diag i).variance ha hab hb]
    exact integral_nonneg fun _ => sq_nonneg _
  · intro u
    have he := (h.projection u).gaussian ha hab hb
    rw [show inc (∑ i, u i • B i) a b = _ from funext (inc_projection u),
      Finset.mul_sum] at he
    simp only [mul_left_comm (b-a) (_^2)] at he
    exact he

theorem finite [Fintype J] {f : J → ι} (hf : Function.Injective f) :
    ConditionalLaw P (𝓕 a) (jointInc (B ∘ f) a b) (normalProduct fun j => (b-a)*v (f j)) :=
  (h.reindex hf).gaussian ha hab hb

end DiagonalBracket
end Kawasaki
