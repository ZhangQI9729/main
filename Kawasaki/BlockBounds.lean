import Kawasaki.BlockTest
import Kawasaki.RapidBlocks
import Kawasaki.BesovSobolev

/-! Both bounds used in the high frequency argument of §6, with
the exponents 4 and -1/2 uniform over all levels. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {N j : ℕ} {ρ : Plane → ℝ} {a d b A : ℝ}

theorem blockVariance_pos (ha : 0 < a) (hd : 0 < d) : 0 < blockVariance a d := by
  unfold blockVariance
  positivity

theorem active_amplitude (h : Cutoff ρ) (hd : 0 < d) (hb : 1/2 ≤ b)
    {k : Frequency} (hk : k ∈ freqBox N) (hj : band ρ j k ≠ 0) :
    amplitude d b (mesh N) ≤ 2*d*dyadicWeight (-1/2) j := by
  have he := mesh_pos N
  have hu : mesh N ≤ 2 / (2:ℝ)^j := by
    rw [mesh,inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith [h.band_scale hj,freqLen_box (mem_freqBox.mp hk)]
  have ht := (rpow_le_rpow_of_exponent_ge he (mesh_le_one N) hb).trans
    (rpow_le_rpow he.le hu (by norm_num))
  rw [div_rpow (by positivity) (by positivity)] at ht
  rw [amplitude,weight_rpow,neg_div,rpow_neg (by positivity)]
  apply (mul_le_mul_of_nonneg_left ht hd.le).trans
  rw [div_eq_mul_inv,← mul_assoc,mul_comm d]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right
    ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1:ℝ)/2 ≤ 1)).trans_eq (rpow_one _)) hd.le

namespace Kac
variable (K : Kac (Grid N)) (β : ℝ) (m : ℤ) (ha : 0 < a) (hd : 0 < d) (hb : 1/2 ≤ b)
    (h : Cutoff ρ) (hk : K.TranslationInvariant) (hA : 0 ≤ A)
    (he : ∑ i, |K.symbol i| ≤ A*fluctScale d b (mesh N))
include hd hb h hk hA he

theorem block_bounds (j : ℕ) {c : ℂ} (hc : ‖c‖ ≤ 1) (v : Torus) :
    K.HeatBounds β (bonds (axes N)) (accel_positive ha b N) m
      (K.blockEval d b ρ j c v) (blockVariance a d * dyadicWeight 4 j)
      (8*A*d * dyadicWeight (-1/2) j) := by
  have hs : activeBox N j ⊆ freqBox N := inter_subset_left
  have hz := fun k (_ : k ∈ activeBox N j) => blockTest_norm (j := j) h hc v k
  intro σ _
  constructor
  · rw [blockEval_eq]
    apply (K.test_bracket_le β ha _ _ _ _ σ).trans
    apply (mul_le_mul_of_nonneg_left ((K.smoothed_bound hk hs hz).trans
      (active_sum N j)) (by positivity : 0 ≤ 4/(a*d^2))).trans_eq
    rw [blockVariance,weight_rpow,rpow_ofNat]
    ring
  intro z
  by_cases hx : ∃ k ∈ freqBox N, band ρ j k ≠ 0
  · obtain ⟨k,hk',hj⟩ := hx
    rw [blockEval_eq]
    refine (K.poly_jump hk hs hz hd he σ _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (active_amplitude h hd hb hk' hj)
      (by positivity : 0 ≤ 4*A)).trans_eq (by ring)
  push Not at hx
  have h0 (τ : Config (Grid N)) : K.blockEval d b ρ j c v τ = 0 := by
    rw [blockEval,blockValue,h.block_on (extension_covers _) j,trigSum_eval,
      sum_eq_zero (fun k hki => by simp [hx k hki]),mul_zero,Complex.zero_re]
  rw [h0,h0,sub_zero,abs_zero]
  exact mul_nonneg (by positivity) (weight_pos _ _).le

end Kac
end Kawasaki
