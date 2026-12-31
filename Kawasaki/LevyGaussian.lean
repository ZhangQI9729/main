import Kawasaki.LevyCharacteristic
import Kawasaki.ConditionalLaw
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The scalar increment is conditionally Gaussian, also in the
degenerate case of variance zero. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
open ProbabilityTheory
open scoped ENNReal

theorem Gaussian_transform {X : W → ℝ} (hx : Measurable X) {v : ℝ} (hv : 0 ≤ v)
    (ha : 𝓕 a ≤ m)
    (h : ∀ G : W → ℂ, Measurable[𝓕 a] G → (∀ w, ‖G w‖ ≤ 1) → ∀ u : ℝ,
      (∫ w, G w * charWave (u*X w) ∂P) =
        Complex.exp (-(v:ℂ) * (u:ℂ)^2 / 2) * (∫ w, G w ∂P)) :
    ConditionalLaw P (𝓕 a) X (gaussianReal 0 v.toNNReal) where
  meas := hx
  restrict A hA := by
    haveI : IsFiniteMeasure (P A • gaussianReal 0 v.toNNReal) :=
      ⟨by simp [Measure.smul_apply,measure_lt_top]⟩
    apply Measure.ext_of_charFun
    funext u
    rw [charFun_apply_real,integral_map hx.aemeasurable (by fun_prop :
      AEStronglyMeasurable (fun x : ℝ => Complex.exp ((u:ℂ)*x*Complex.I)) _),
      charFun_apply_real,integral_smul_measure,← charFun_apply_real,charFun_gaussianReal,
      Real.coe_toNNReal v hv]
    have hk := h (A.indicator fun _ => 1) (measurable_const.indicator hA)
      (fun w => by by_cases hm : w ∈ A <;> simp [hm]) u
    simp_rw [← Set.indicator_mul_left A (fun _ => (1:ℂ)) (fun w => charWave (u*X w)),one_mul,integral_indicator (ha _ hA),setIntegral_const,
      charWave,Complex.ofReal_mul] at hk
    rw [hk]
    simp only [Complex.real_smul,Measure.real,mul_one,Complex.ofReal_zero,mul_zero,
      zero_mul,zero_sub,neg_mul,neg_div]
    exact mul_comm _ _

theorem LinearBracket.gaussian (h : LinearBracket P 𝓕 T M M c)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ConditionalLaw P (𝓕 a) (inc M a b) (gaussianReal 0 ((b-a)*c).toNNReal) := by
  apply Gaussian_transform ((h.left.mart.inc_meas ha hab hb).mono (𝓕.le b) le_rfl)
    _ (𝓕.le a) (fun _ => h.characteristic ha hab hb)
  rw [← h.variance ha hab hb]
  exact integral_nonneg fun _ => sq_nonneg _

end Kawasaki
