import Kawasaki.ChaosCopy

/-! Dimension-free moment estimate for tested Wick powers through
degree four. No hypercontractivity theorem is taken as an input. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology
noncomputable section
namespace Kawasaki.Chaos
variable {ι τ Ω : Type} [Fintype ι] {u : ι → ℝ} {m p : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v B : ℝ} {X : Ω → ℝ}

variable (S : Finset τ) (A : τ → ι → ℝ) (c : τ → ℝ)
    (hu : ∀ i, 0 ≤ u i)
include hu

theorem crossed_moment (hp : 0 < p) (hB : 0 ≤ B)
    (h : ∀ k, (∫ x, test u m S A (coeff A c k) x ^ (2*p) ∂normalProduct u) ≤
      (B * gram u m S A (coeff A c k)) ^ p) :
    (∫ x, ∫ y, crossed u m S A c (x,y)^(2*p) ∂normalProduct u ∂normalProduct u) ≤
      (2*p*B * gram u (m+1) S A c)^p := by
  let F := fun k => test u m S A (coeff A c k)
  let G := fun x => ∑ i, F i x ^ 2 * u i
  have hl (k : ι) : AllLp (normalProduct u) (F k) := test_lp _ _ _ hu _
  have hg : AllLp (normalProduct u) G :=
    AllLp.finset _ fun i _ => ((hl i).npow 2).mul (AllLp.const _)
  have hc := ((crossed_lp S A c hu m).npow (2*p)).integrable
  apply le_trans (b := ∫ x, (2*p*G x)^p ∂normalProduct u)
  · apply integral_mono hc.integral_prod_left (((AllLp.const _).mul hg).npow _).integrable
    intro x
    dsimp only
    simp_rw [crossed_lin]
    have he : G x = cov u (fun i => F i x) (fun i => F i x) := by simp [G,cov,sq]
    rw [he]
    exact gauss_moment (lin_law hu _) (cov_self hu _) _
  simp_rw [mul_pow (2*(p:ℝ))]
  rw [integral_const_mul,mul_assoc (2*(p:ℝ)) B, mul_pow (2*(p:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht := moment_sum hp Finset.univ hu
    (fun i => mul_nonneg hB (gram_nonneg S A (coeff A c i) hu m)) hl h
  simp only [mul_assoc B,← Finset.mul_sum,gram_step] at ht
  exact ht

theorem moment (hp : 0 < p) (hm : m ≤ 4) :
    (∫ x, test u m S A c x ^ (2*p) ∂normalProduct u) ≤
      ((32*(p:ℝ))^m * gram u m S A c) ^ p := by
  induction m generalizing u c with
  | zero => simp [test,gram_zero,pow_mul]
  | succ m ih =>
    apply (compare_moment S A c hu (by omega : m ≤ 3) p).trans
    apply (crossed_moment S A c (double_nonneg hu) hp
      (by positivity : (0:ℝ) ≤ (32*(p:ℝ))^m)
      (fun k => ih _ (double_nonneg hu) (by omega))).trans
    rw [gram_double,← mul_assoc]
    apply pow_le_pow_left₀ (by have := gram_nonneg S A c hu (m+1); positivity)
    apply mul_le_mul_of_nonneg_right _ (gram_nonneg S A c hu _)
    have ht : (2:ℝ)^(m+1) ≤ 16 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm).trans_eq (by norm_num)
    apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*(p:ℝ)*(32*(p:ℝ))^m)).trans_eq
    ring

end Kawasaki.Chaos
