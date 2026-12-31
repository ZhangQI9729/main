import Kawasaki.AuxRates

/-! §3. The deleted diagonal is controlled even at the edge of the
Fourier box. The pointwise variance bound implies the logarithmic sum. -/
open Filter Finset Real
noncomputable section
namespace Kawasaki
variable {N : ℕ} {k : Frequency} {S : Kac (Grid N)} {b g d B C c θ Q T γ : ℝ}

theorem mesh_frequency_le (hi : InBox N k) : mesh N*freqLen k ≤ 1 := by
  rw [mesh,inv_mul_le_iff₀ (by positivity)]
  linarith [freqLen_box hi]

theorem deleted_freq_decay (hγ : 0 < γ) (hγ' : γ ≤ 1) (hi : InBox N k)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hs : |S.symbol (index N k)| ≤ C/(1+mesh N/γ*freqLen k) + B*γ^2) :
    |S.symbol (index N k)| * (mesh N/γ*freqLen k) ≤ C+B := by
  have hl := freqLen_nonneg k
  have hx := mesh_pos N
  have hp : 0 ≤ mesh N/γ*freqLen k := by positivity
  apply (mul_le_mul_of_nonneg_right hs hp).trans
  rw [add_mul]
  apply add_le_add
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  · rw [show B*γ^2*(mesh N/γ*freqLen k) = B*γ*(mesh N*freqLen k) by field_simp]
    exact (mul_le_of_le_one_right (by positivity) (mesh_frequency_le hi)).trans
      (mul_le_of_le_one_right hB hγ')

theorem freq_square_le (hg : 0 < g) (hd : 0 < d)
    (hs : |S.symbol (index N k)| * (physRange g b (mesh N)*freqLen k) ≤ T) :
    S.symbol (index N k)^2 * freqLen k^2 ≤
      (T^2*g^2/d^2)*fluctScale d b (mesh N) := by
  have hp : 0 < physRange g b (mesh N) := div_pos (mesh_pos _) (range_positive hg _ _)
  have hl := freqLen_nonneg k
  have ht := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow,sq_abs,mul_pow] at ht
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [mul_assoc _ (fluctScale _ _ _),fluct_range (mesh_pos N),
    show T^2*g^2/d^2*(d^2/g^2) = T^2 by field_simp]
  linarith

theorem RateBounds.positive (h : RateBounds S Q θ c C) (hc : 0 < c) (hQ : 0 < Q)
    (hi : InBox N k) (hk : k ≠ 0) : 0 < S.auxDecay Q θ k := by
  have hl := freqLen_pos hk
  exact lt_of_lt_of_le (by unfold rateWeight; positivity) (h k hi hk).1

theorem RateBounds.variance_le (h : RateBounds S Q θ c C) (hc : 0 < c) (hQ : 0 < Q)
    (hi : InBox N k) (hs : S.symbol (index N k)^2*freqLen k^2 ≤ T*Q) :
    0 ≤ S.auxVariance Q θ k ∧ S.auxVariance Q θ k ≤ max 1 T / c * (freqLen k^2)⁻¹ := by
  by_cases hk : k = 0
  · simp [Kac.auxVariance,hk]
  have hp := h.positive hc hQ hi hk
  have hl := freqLen_pos hk
  have hl' := h k hi hk
  rw [Kac.auxVariance,if_neg hk]
  refine ⟨div_nonneg (sq_nonneg _) hp.le,?_⟩
  have ht : 0 < max 1 T := by positivity
  rw [div_le_iff₀ hp,mul_right_comm,← div_eq_mul_inv,le_div_iff₀ (by positivity),div_mul_eq_mul_div,le_div_iff₀ hc]
  have hu : S.symbol (index N k)^2*freqLen k^2 ≤ max 1 T * rateWeight Q k := by
    unfold rateWeight
    rw [mul_min_of_nonneg _ _ ht.le]
    exact le_min (mul_le_mul_of_nonneg_right ((S.square_bound _).trans (le_max_left _ _))
      (sq_nonneg _)) (hs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ.le))
  linarith [mul_le_mul_of_nonneg_right hu hc.le,mul_le_mul_of_nonneg_left hl'.1 ht.le]

theorem RateBounds.variance_estimates (h : RateBounds S Q θ c C) (hc : 0 < c) (hQ : 0 < Q)
    (hs : ∀ i, InBox N i → S.symbol (index N i)^2*freqLen i^2 ≤ T*Q) :
    (∀ i, InBox N i → 0 ≤ S.auxVariance Q θ i ∧
      S.auxVariance Q θ i ≤ 4*(max 1 T/c)/(1+freqLen i)^2) ∧
    ∑ i ∈ freqBox N, S.auxVariance Q θ i ≤ 8*(max 1 T/c)*(1+|log (mesh N)|) := by
  have hconst : 0 < max 1 T/c := by positivity
  constructor
  · intro i hi
    obtain ⟨hp,hu⟩ := h.variance_le hc hQ hi (hs i hi)
    refine ⟨hp,?_⟩
    by_cases hk : i = 0
    · rw [Kac.auxVariance,if_pos hk]
      apply div_nonneg (by positivity) (sq_nonneg _)
    apply hu.trans
    have hl := unit_frequency hk
    have hv := freqLen_pos hk
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
    have hs' := pow_le_pow_left₀ (show 0 ≤ 1+freqLen i by positivity)
      (show 1+freqLen i ≤ 2*freqLen i by linarith) 2
    linarith [mul_le_mul_of_nonneg_left hs' hconst.le]
  · apply (sum_le_sum fun i hi => (h.variance_le hc hQ (mem_freqBox.mp hi)
      (hs i (mem_freqBox.mp hi))).2).trans
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left (green_sum N) hconst.le).trans
    exact le_of_eq (by ring)

end Kawasaki
