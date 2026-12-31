import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.MeanInequalities

/-! A weighted power inequality including the endpoint p=1.
The weight only needs a mass upper bound. -/
open MeasureTheory Real
noncomputable section
namespace Kawasaki

theorem tangent_power {p a t : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    a * (p * t ^ (p-1)) ≤ a^p + (p-1) * t^p := by
  rcases hp.eq_or_lt with h|h
  · subst p; simp
  have hpq := Real.HolderConjugate.conjExponent h
  have hy := Real.young_inequality_of_nonneg ha (by positivity : 0 ≤ t ^ (p-1)) hpq
  rw [← Real.rpow_mul ht, hpq.sub_one_mul_conj] at hy
  have h1 := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ p)
  rw [mul_add,mul_div_cancel₀ _ (by linarith : p ≠ 0),
    ← mul_div_assoc, mul_comm p (t^p),mul_div_assoc,hpq.div_conj_eq_sub_one] at h1
  linarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {C p : ℝ}

theorem power_times_self {t : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ p) :
    t ^ (p-1) * t = t^p := by
  conv_lhs => rhs; rw [← Real.rpow_one t]
  rw [← Real.rpow_add' ht (by linarith : p-1+1 ≠ 0), sub_add_cancel]

theorem weighted_power (hp : 1 ≤ p) (hC : 0 < C) {K f : X → ℝ}
    (hK : ∀ x, 0 ≤ K x) (hf : ∀ x, 0 ≤ f x)
    (hi : Integrable K μ) (hb : ∫ x, K x ∂μ ≤ C)
    (h1 : Integrable (fun x => K x * f x) μ)
    (hpw : Integrable (fun x => K x * f x ^ p) μ) :
    (∫ x, K x * f x ∂μ)^p ≤ C^(p-1) * ∫ x, K x * f x ^ p ∂μ := by
  let A := ∫ x, K x * f x ∂μ
  let B := ∫ x, K x * f x ^ p ∂μ
  let t := A / C
  have ht : 0 ≤ t := div_nonneg (integral_nonneg fun x => mul_nonneg (hK x) (hf x)) hC.le
  have hA : A = C*t := (mul_div_cancel₀ A hC.ne').symm
  have h2 := hi.mul_const ((p-1) * t^p)
  have htang : ∀ x, K x * f x * (p * t ^ (p-1)) ≤ K x * f x ^ p + K x * ((p-1) * t^p) := by
    intro x
    rw [mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (tangent_power hp (hf x) ht) (hK x)
  have hw := integral_mono (h1.mul_const _) (hpw.add h2) htang
  simp only [Pi.add_apply, integral_add hpw h2, integral_mul_const] at hw
  change A * (p * t ^ (p-1)) ≤ B + (∫ x, K x ∂μ) * ((p-1) * t^p) at hw
  have he : A * (p * t ^ (p-1)) = p*C*t^p := by
    rw [hA,show C*t*(p*t^(p-1)) = p*C*(t^(p-1)*t) by ring, power_times_self ht hp]
  rw [he] at hw
  have hsub := sub_nonneg.mpr hp
  have hct : C * t^p ≤ B := by
    linarith [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (p-1)*t^p)]
  change A^p ≤ C^(p-1) * B
  rw [hA,Real.mul_rpow hC.le ht,← power_times_self hC.le hp,mul_assoc]
  exact mul_le_mul_of_nonneg_left hct (by positivity)

end Kawasaki
