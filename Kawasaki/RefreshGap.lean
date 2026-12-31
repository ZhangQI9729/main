import Kawasaki.RefreshFourier

/-! Strict contraction for two auxiliary updates driven by exactly
the same centered spin fluctuation and exchange correction. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}

structure Gap (K : Kac (Grid N)) (β t l : ℝ) : Prop where
  translation : K.TranslationInvariant
  temperature : |β| ≤ 2
  step : 0 < t
  small : t ≤ 1/4
  pos : 0 < l
  le : l ≤ 1
  spectral : ∀ i ∈ freqBox N, i ≠ 0 → |β*K.symbol (index N i)| ≤ 1-l

namespace Gap
variable (h : Gap K β t l)
include h

theorem interval : 0 ≤ 1-t*l ∧ 1-t*l < 1 := by
  constructor
  · linarith [mul_le_of_le_one_right h.step.le h.le,h.small]
  · linarith [mul_pos h.step h.pos]

theorem decay (hi : i ∈ freqBox N) (hi' : i ≠ 0) :
    l ≤ 1-β*K.symbol (index N i) := by
  linarith [(abs_le.mp (h.spectral i hi hi')).2]

theorem factor_bounds (hi : i ∈ freqBox N) (hi' : i ≠ 0) :
    0 ≤ factor K β t i ∧ factor K β t i ≤ 1-t*l := by
  have ha := abs_le.mp (h.spectral i hi hi')
  unfold factor
  constructor
  · have hu : -1 ≤ β*K.symbol (index N i) := by linarith [ha.1,h.pos]
    linarith [mul_le_mul_of_nonneg_left hu h.step.le,h.small]
  linarith [mul_le_mul_of_nonneg_left ha.2 h.step.le]

theorem applied_sq (hf : ∑ x, f x = 0) :
    β^2 * (∑ x, K.apply f x^2) ≤ (1-l)^2 * ∑ x, f x^2 := by
  apply (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < Fintype.card (Grid N))).mp
  rw [mul_div_assoc,mul_div_assoc,hat_sq,hat_sq,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [hat_apply h.translation,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,← mul_assoc,← mul_pow]
  by_cases hi' : i = 0
  · rw [hi',hat_zero hf,norm_zero]; simp
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact sq_le_sq.mpr ((h.spectral i hi hi').trans (le_abs_self _))

theorem update_sq (hM : |M| < 1) (f g : Grid N → ℝ) :
    let d := fun x => centered M (fun j => β*f j) x - centered M (fun j => β*g j) x
    ∑ x, ((1-t)*(f x - g x) + t*K.apply d x)^2 ≤
      (1-t*l)*∑ x, (f x - g x)^2 := by
  intro d
  have hd : ∑ x, d x = 0 := by simp only [d,sum_sub_distrib,centered_sum hM,sub_self]
  have hc : ∑ x, d x^2 ≤ β^2 * ∑ x, (f x - g x)^2 := by
    have he := centered_contract hM (fun j => β*f j) (fun j => β*g j)
    simp only [← mul_sub,mul_pow,← mul_sum] at he
    exact he
  have he : ∑ x, K.apply d x^2 ≤ (1-l)*∑ x, (f x - g x)^2 := by
    by_cases hb : β = 0
    · have he : ∀ x, K.apply d x = 0 := by simp [Kac.apply,d,hb]
      simp only [he,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero]
      exact mul_nonneg (sub_nonneg.mpr h.le) (sum_nonneg fun _ _ => sq_nonneg _)
    apply le_of_mul_le_mul_left _ (pow_pos (abs_pos.mpr hb) 2)
    rw [sq_abs]
    apply (h.applied_sq hd).trans
    apply (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith [h.pos,h.le]
  have ht : 0 ≤ t*(1-t) := mul_nonneg h.step.le (by linarith [h.small])
  have hs (x : Grid N) : ((1-t)*(f x-g x)+t*K.apply d x)^2 ≤
      (1-t)*(f x-g x)^2+t*K.apply d x^2 := by
    linarith [mul_nonneg ht (sq_nonneg (f x - g x - K.apply d x))]
  apply (sum_le_sum fun i _ => hs i).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith [mul_le_mul_of_nonneg_left he h.step.le]

end Gap
end Kawasaki.Refresh
