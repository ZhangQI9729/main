import Kawasaki.WeightedPower
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The row and column mass test for complex integral operators over
finite measures. Both Haar probability and finite counting measure qualify. -/
open MeasureTheory Real
noncomputable section
namespace Kawasaki
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {C p L : ℝ} {K : X → X → ℂ} {f : X → ℂ}

omit [IsFiniteMeasure μ] in
theorem kernel_sup {w : X → ℂ} (hi : Integrable w μ)
    (hw : (∫ y, ‖w y‖ ∂μ) ≤ C) (hL : 0 ≤ L) (hf : ∀ᵐ y ∂μ, ‖f y‖ ≤ L) :
    ‖∫ y, w y * f y ∂μ‖ ≤ C * L := by
  apply le_trans (norm_integral_le_of_norm_le (hi.norm.mul_const L) ?_)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hw hL
  filter_upwards [hf] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

theorem kernel_operator (hC : 0 < C) (hp : 1 ≤ p)
    (hm : Measurable (Function.uncurry K)) (hb : ∀ x y, ‖K x y‖ ≤ L)
    (hr : ∀ x, (∫ y, ‖K x y‖ ∂μ) ≤ C) (hc : ∀ y, (∫ x, ‖K x y‖ ∂μ) ≤ C)
    (hf : Integrable f μ) (hfp : Integrable (fun y => ‖f y‖^p) μ) :
    (∫ x, ‖∫ y, K x y * f y ∂μ‖^p ∂μ) ≤ C^p * ∫ y, ‖f y‖^p ∂μ := by
  let g (x y : X) := ‖K x y‖ * ‖f y‖^p
  have hi : Integrable (Function.uncurry g) (μ.prod μ) := by
    apply (hfp.comp_snd μ).bdd_mul hm.norm.aestronglyMeasurable (c := L)
    exact ae_of_all _ fun z => by rw [norm_norm]; exact hb _ _
  have hs (x : X) : ‖∫ y, K x y * f y ∂μ‖^p ≤ C^(p-1) * ∫ y, g x y ∂μ := by
    have hk : Integrable (K x) μ :=
      Integrable.of_bound hm.of_uncurry_left.aestronglyMeasurable L (ae_of_all _ (hb x))
    have hh : ∀ᵐ y ∂μ, ‖‖K x y‖‖ ≤ L := ae_of_all _ fun y => by rw [norm_norm]; exact hb _ _
    apply le_trans (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm _) (by linarith : 0 ≤ p))
    simp only [norm_mul]
    exact weighted_power hp hC (fun y => norm_nonneg (K x y)) (fun y => norm_nonneg (f y))
      hk.norm (hr x) (hf.norm.bdd_mul hk.norm.aestronglyMeasurable hh)
      (hfp.bdd_mul hk.norm.aestronglyMeasurable hh)
  have hh : (∫ x, ∫ y, g x y ∂μ ∂μ) ≤ C * ∫ y, ‖f y‖^p ∂μ := by
    rw [integral_integral_swap hi, ← integral_const_mul]
    apply integral_mono hi.integral_prod_right (hfp.const_mul C)
    intro y
    change (∫ x, ‖K x y‖ * ‖f y‖^p ∂μ) ≤ _
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hc y) (by positivity)
  apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun x => by
    change (0:ℝ) ≤ ‖∫ y, K x y * f y ∂μ‖^p; positivity)
    (hi.integral_prod_left.const_mul (C^(p-1))) (ae_of_all _ hs))
  change (∫ x, C^(p-1) * ∫ y, g x y ∂μ ∂μ) ≤ _
  rw [integral_const_mul, ← power_times_self hC.le hp, mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end Kawasaki
