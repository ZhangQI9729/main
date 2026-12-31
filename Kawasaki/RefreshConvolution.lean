import Kawasaki.RefreshRow

/-! Finite-time Laplace transform of the discrete auxiliary convolution.
The bound is uniform in the number of steps and uses the same spectral
variance as the continuous-time convolution. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}
variable {u : Spectrum} {m : ℤ} {n : ℕ}

def unitTest (N : ℕ) (u : Spectrum) :=
  u 0 = 0 ∧ ∀ i ∈ freqBox N, ‖u i‖ ≤ 1

def variance (K : Kac (Grid N)) (Q β : ℝ) (u : Spectrum) :=
  ∑ i ∈ freqBox N, ‖u i‖^2 * K.auxVariance Q β i

namespace Gap
variable (h : Gap K β t l)
include h
theorem unit_damp (hu : unitTest N u) : unitTest N (damp K β t u) := by
  refine ⟨by simp [damp,hu.1],fun i hi => ?_⟩
  by_cases he : i = 0
  · simp [he,damp,hu.1]
  obtain ⟨hp,hl⟩ := h.factor_bounds hi he
  rw [damp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  exact mul_le_one₀ (hu.2 i hi) hp (hl.trans h.interval.2.le)

theorem variance_step (hQ : 0 < Q) (hi : i ∈ freqBox N) (hn : i ≠ 0) :
    factor K β t i ^ 2 * K.auxVariance Q β i + t/Q*K.symbol (index N i)^2 ≤
      K.auxVariance Q β i := by
  obtain ⟨hp,hl⟩ := h.factor_bounds hi hn
  have hf := pow_le_of_le_one hp (hl.trans h.interval.2.le) (by decide : (2:ℕ) ≠ 0)
  apply (add_le_add (mul_le_mul_of_nonneg_right hf (h.variance_pos hQ hi)) le_rfl).trans
  have hd := h.pos.trans_le (h.decay hi hn)
  rw [factor,Kac.auxVariance,if_neg hn,Kac.auxDecay]
  exact le_of_eq (by field_simp; ring)

theorem variance_decay (hQ : 0 < Q) (hu : unitTest N u) :
    variance K Q β (damp K β t u) + t/Q*(∑ i ∈ freqBox N, ‖smooth K u i‖^2) ≤
      variance K Q β u := by
  rw [variance,variance,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  simp only [damp,smooth,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  by_cases hn : i = 0
  · simp [hn,hu.1]
  linarith [mul_le_mul_of_nonneg_left (h.variance_step hQ hi hn) (sq_nonneg ‖u i‖)]

theorem variance_cost (hd : 0 < δ) (hQ : Q = Fintype.card (Grid N)*δ^2)
    (hu : unitTest N u) :
    mgfCost*t*(∑ i, row N δ (smooth K u) i ^ 2) + mgfCost*variance K Q β (damp K β t u)
    ≤ mgfCost*variance K Q β u := by
  have hp : 0 < Q := by rw [hQ]; positivity
  have he := h.variance_decay hp hu
  apply (add_le_add (mul_le_mul_of_nonneg_left (row_sq hQ (smooth K u))
    (mul_nonneg mgfCost_pos.le h.step.le)) le_rfl).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left he mgfCost_pos.le)
  exact le_of_eq (by ring)

theorem exponential (hs : Scheme K β t m) (hd : 0 < δ) (hQ : Q = Fintype.card (Grid N)*δ^2)
    (hL : ∑ k, |K.symbol k| ≤ Fintype.card (Grid N)*δ/4) (hu : unitTest N u) (n : ℕ) :
    avg K β t m n (fun _ z => exp (test δ u z)) ≤ exp (mgfCost*variance K Q β u) := by
  induction n generalizing u with
  | zero =>
    have he : test δ u (0 : Grid N → ℝ) = 0 := by simp [test,hat,dft,rawFT]
    rw [avg,← sum_mul,hs.mass,_root_.one_mul,he,exp_zero,Real.one_le_exp_iff]
    have hp : 0 < Q := by rw [hQ]; positivity
    exact mul_nonneg mgfCost_pos.le (sum_nonneg fun i hi =>
      mul_nonneg (sq_nonneg _) (h.variance_pos hp hi))
  | succ n ih =>
    let v := damp K β t u
    let C := mgfCost*t*∑ i, row N δ (smooth K u) i ^ 2
    rw [avg]
    apply le_trans (b := avg K β t m n (fun _ z => exp C * exp (test δ v z)))
    · apply hs.mono
      intro σ z hσ _
      simp only [test_step h.translation,exp_add,one_mul]
      rw [mul_comm (exp C)]
      exact mul_le_mul_of_nonneg_left
        (conditional_exp K h.temperature h.step.le (hs.sector _ hσ) _ (smooth_small hd hu.2 hL))
        (exp_pos _).le
    rw [avg_mul]
    apply (mul_le_mul_of_nonneg_left (ih (h.unit_damp hu)) (exp_pos C).le).trans
    rw [← exp_add]
    exact exp_le_exp.mpr (h.variance_cost hd hQ hu)

end Gap
end Kawasaki.Refresh
