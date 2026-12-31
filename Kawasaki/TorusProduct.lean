import Kawasaki.ProductEstimate

/-! §2, l:mult. The product on the large spaces is defined through an
absolutely summable series for every output coefficient. We check convergence
of the whole projected series in C(𝕋²) before estimating its norm. -/
open Finset Real
noncomputable section
namespace Kawasaki

def productCoeff (ρ : Plane → ℝ) (u w : Spectrum) : Spectrum := fun k =>
  ∑' p, fourierT (blockProduct ρ u w p) k

variable {ρ : Plane → ℝ} {s t C A B : ℝ} {u w : Spectrum}

theorem Cutoff.band_exists (h : Cutoff ρ) (k : Frequency) : ∃ j, band ρ j k ≠ 0 := by
  by_contra! hz
  have ht := (h.band_sum_one k).tsum_eq
  simp [hz] at ht

theorem block_hasSum {I : Type*} {a : I → Spectrum} {b : Spectrum}
    (ha : ∀ k, HasSum (fun p => a p k) (b k)) (ρ : Plane → ℝ) (l : ℕ) :
    HasSum (fun p => block ρ l (a p)) (block ρ l b) := by
  unfold block trigSum
  exact hasSum_sum fun k _ => ((ha k).mul_left (band ρ l k : ℂ)).smul_const (charT k)

namespace ProductRule
variable (r : ProductRule s t C) (h : Cutoff ρ)
include r h

theorem torus_series (hu : BesovBound ρ s u A) (hw : BesovBound ρ t w B) (l : ℕ) :
    let F := fun p => block ρ l (fourierT (blockProduct ρ u w p))
    Summable (fun p => ‖F p‖) ∧
    (∑' p, ‖F p‖) ≤ 2*h.smoothC*A*B * (C * dyadicWeight (-t) l) := by
  have ha := hu.nonneg
  have hb := hw.nonneg
  have hc := h.smoothC_pos
  apply r.estimate l _ (by positivity)
  intro p hp
  refine ⟨h.product_interacts hp,?_⟩
  apply (h.block_bound _ _).trans
  apply (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul
    (hu.block_le p.1) (hw.block_le p.2) (norm_nonneg _)
    (mul_nonneg (weight_pos _ _).le ha))) (by positivity : 0 ≤ 2*h.smoothC)).trans
  exact le_of_eq (by ring)

theorem coeff_series (hu : BesovBound ρ s u A) (hw : BesovBound ρ t w B) (k : Frequency) :
    Summable (fun p => fourierT (blockProduct ρ u w p) k) := by
  obtain ⟨l,hl⟩ := h.band_exists k
  have he : (band ρ l k:ℂ) ≠ 0 := by exact_mod_cast hl
  apply Summable.of_norm_bounded ((r.torus_series h hu hw l).1.mul_left ‖(band ρ l k:ℂ)⁻¹‖)
  intro p
  have ht := fourierT_le (block ρ l (fourierT (blockProduct ρ u w p))) k
  have hv := mul_le_mul_of_nonneg_left ht (norm_nonneg (band ρ l k:ℂ)⁻¹)
  rwa [h.block_coeff,← norm_mul,inv_mul_cancel_left₀ he] at hv

theorem torus (hu : BesovBound ρ s u A) (hw : BesovBound ρ t w B) :
    BesovBound ρ t (productCoeff ρ u w) (2*h.smoothC*C*A*B) := by
  intro l
  have hf := block_hasSum (a := fun p => fourierT (blockProduct ρ u w p))
    (b := productCoeff ρ u w) (fun k => (r.coeff_series h hu hw k).hasSum) ρ l
  obtain ⟨hs,ht⟩ := r.torus_series h hu hw l
  rw [blockSize,← hf.tsum_eq]
  apply (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hs).trans ht) (weight_pos _ _).le).trans
  rw [weight_neg]
  exact le_of_eq (by have := weight_pos t l; field_simp)

end ProductRule
end Kawasaki
