import Kawasaki.CriticalEnergy

/-! Nonnegative weighted Jensen and summation for estimates with an
integrable majorant. A zero mass does not require a separate convention. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
variable {u v b L : ℝ}
variable {ι : Type} {J : Finset ι} {a x : ι → ℝ}

theorem weighted_powers (hp : 0 < p) (ha : ∀ i ∈ J, 0 ≤ a i)
    (hx : ∀ i ∈ J, 0 ≤ x i) (hb : ∑ i ∈ J, a i ≤ b) :
    (∑ i ∈ J, a i*x i)^p ≤ b^(p-1) * ∑ i ∈ J, a i*(x i)^p := by
  let d := ∑ i ∈ J, a i
  have hd : 0 ≤ d := sum_nonneg ha
  rcases hd.eq_or_lt with he|he
  · have h0 := (sum_eq_zero_iff_of_nonneg ha).mp he.symm
    rw [sum_eq_zero (fun i hi => by rw [h0 i hi,zero_mul]),
      sum_eq_zero (fun i hi => by rw [h0 i hi,zero_mul]),zero_pow hp.ne',mul_zero]
  have hu : ∑ i ∈ J, d⁻¹*a i = 1 := by rw [← mul_sum]; exact inv_mul_cancel₀ he.ne'
  have ht := (convexOn_pow p).map_sum_le
    (fun i hi => mul_nonneg (inv_pos.mpr he).le (ha i hi)) hu (p := x) hx
  simp only [smul_eq_mul,mul_assoc,← mul_sum] at ht
  rw [mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity),← mul_assoc,
    ← div_eq_mul_inv,show d^p/d = d^(p-1) by rw [pow_sub₀ _ he.ne' hp,pow_one,div_eq_mul_inv]] at ht
  apply ht.trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hb _)
    (sum_nonneg fun i hi => mul_nonneg (ha i hi) (pow_nonneg (hx i hi) _))

omit [IsProbabilityMeasure P] in
theorem upper_weighted (hp : 0 < p) (ha : ∀ i ∈ J, 0 ≤ a i)
    (hb : ∑ i ∈ J, a i ≤ b) (hL : 0 ≤ L)
    {F : ι → State N → ℝ} (hf : ∀ i ∈ J, ∀ w, 0 ≤ F i w)
    (he : ∀ i ∈ J, Upper P (fun w => F i w^p) L) :
    Upper P (fun w => (∑ i ∈ J, a i * F i w)^p) (b^p * L) := by
  have hd := (sum_nonneg ha).trans hb
  have hx := Upper.sum J fun i hi => (he i hi).scale (ha i hi)
  apply (hx.scale (pow_nonneg hd (p-1))).mono
  · exact ae_of_all _ fun w => weighted_powers hp ha (fun i hi => hf i hi w) hb
  · rw [← sum_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hL
    exact (mul_le_mul_of_nonneg_left hb (pow_nonneg hd (p-1))).trans_eq
      (by rw [← pow_succ,Nat.sub_add_cancel hp])

theorem weight_power (s : ℝ) (j p : ℕ) :
    dyadicWeight s j ^ p = dyadicWeight (s*p) j := by
  rw [weight_rpow,weight_rpow,← Real.rpow_mul_natCast (by positivity)]

theorem gridL2_nonneg (f : Grid N → ℂ) : 0 ≤ gridL2Sq f := by unfold gridL2Sq; positivity

end Kawasaki.Auxiliary
