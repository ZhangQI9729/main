import Kawasaki.RefreshGap

/-! A forward-invariant Fourier bound for the remainder driven by
a bounded forcing. Its sum only costs the absolute symbol sum
and the trace of the auxiliary covariance. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}

def envelope (K : Kac (Grid N)) (Q β : ℝ) (i : Frequency) :=
  |K.symbol (index N i)| + 2*Q*K.auxVariance Q β i

def Region (K : Kac (Grid N)) (Q β R : ℝ) (y : Grid N → ℝ) :=
  (∑ x, y x = 0) ∧ ∀ i ∈ freqBox N, ‖hat y i‖ ≤ R * envelope K Q β i

theorem envelope_sum (K : Kac (Grid N)) (Q β : ℝ) :
    ∑ i ∈ freqBox N, envelope K Q β i =
    (∑ k, |K.symbol k|) + 2*Q*∑ i ∈ freqBox N, K.auxVariance Q β i := by
  simp only [envelope,sum_add_distrib,← mul_sum,sum_index N (fun k => |K.symbol k|)]

theorem Region.bound (h : Region K Q β R y)
    (he : R * ∑ i ∈ freqBox N, envelope K Q β i ≤ δ) (x : Grid N) :
    |y x| ≤ δ := by
  rw [mul_sum] at he
  exact (hat_sup y x).trans ((sum_le_sum h.2).trans he)

namespace Gap
variable (h : Gap K β t l)
include h

theorem variance_pos (hQ : 0 < Q) (hi : i ∈ freqBox N) :
    0 ≤ K.auxVariance Q β i := by
  unfold Kac.auxVariance
  split
  · exact le_rfl
  next hne => exact div_nonneg (sq_nonneg _) (mul_nonneg hQ.le
    (h.pos.le.trans (h.decay hi hne)))

theorem envelope_pos (hQ : 0 < Q) (hi : i ∈ freqBox N) :
    0 ≤ envelope K Q β i :=
  add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (h.variance_pos hQ hi))

theorem envelope_step (hQ : 0 < Q) (hi : i ∈ freqBox N) (hne : i ≠ 0) :
    factor K β t i * envelope K Q β i + t * |K.symbol (index N i)| ≤
      envelope K Q β i := by
  let a := K.symbol (index N i)
  have hd : 0 < 1-β*a := h.pos.trans_le (h.decay hi hne)
  have he : (1-β*a) * envelope K Q β i = (1-β*a) * |a| + 2*a^2 := by
    change (1-β*a)*(|a|+2*Q*K.auxVariance Q β i) = _
    rw [Kac.auxVariance,if_neg hne,Kac.auxDecay]
    change (1-β*a)*(|a|+2*Q*(a^2/(Q*(1-β*a)))) = _
    field_simp
  have hu : β*a*|a| ≤ 2*a^2 := by
    have hx : β*a ≤ 2*|a| :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_right h.temperature (abs_nonneg _)))
    rw [← sq_abs, sq, ← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  change (1-t+t*β*a)*envelope K Q β i+t*|a| ≤ _
  linarith [mul_le_mul_of_nonneg_left
    (show |a| ≤ (1-β*a)*envelope K Q β i by linarith) h.step.le]

theorem region_init (hQ : 0 < Q) (hR : 0 ≤ R) : Region K Q β R 0 := by
  refine ⟨by simp,fun i hi => ?_⟩
  exact (hat_bound (f := (0 : Grid N → ℝ)) (r := 0) (by simp) i).trans
    (mul_nonneg hR (h.envelope_pos hQ hi))

theorem region_step (hQ : 0 < Q) (hR : 0 ≤ R) (hy : Region K Q β R y)
    (hf : ∑ x, f x = 0) (hr : ∀ x, |f x| ≤ R) :
    Region K Q β R (fun x => lin K β t y x + t*K.apply f x) := by
  have hm : ∑ x, (lin K β t y x + t*K.apply f x) = 0 := by
    rw [sum_add_distrib,lin_center hy.1,← mul_sum,apply_total,hf,mul_zero,add_zero]
  refine ⟨hm,fun i hi => ?_⟩
  by_cases hn : i = 0
  · rw [hn,hat_zero hm,norm_zero,← hn]
    exact mul_nonneg hR (h.envelope_pos hQ hi)
  rw [hat_add,hat_lin h.translation,hat_scale,hat_apply h.translation]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.step,
    abs_of_nonneg (h.factor_bounds hi hn).1]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hy.2 i hi) (h.factor_bounds hi hn).1)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hat_bound hr i)
      (abs_nonneg _)) h.step.le)).trans
  linarith [mul_le_mul_of_nonneg_left (h.envelope_step hQ hi hn) hR]

end Gap
end Kawasaki.Refresh
