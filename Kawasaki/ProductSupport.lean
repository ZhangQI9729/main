import Kawasaki.AliasTriangle

/-! A nonzero projected product forces the same inequalities on the
three levels in the continuum and on the grid. -/
open Finset
noncomputable section
namespace Kawasaki
variable {N i j l : ℕ} {ρ : Plane → ℝ}

theorem dft_injective (N : ℕ) : Function.Injective (dft (N := N)) := by
  intro f g he
  funext x
  rw [← dft_inversion f,← dft_inversion g,he]

theorem dft_nonzero {f : Grid N → ℂ} (hf : f ≠ 0) : ∃ x, dft f x ≠ 0 := by
  by_contra! h
  apply hf
  apply dft_injective
  funext x
  rw [h]
  simp [dft,rawFT]

theorem fourierT_nonzero {f : C(Torus,ℂ)} (hf : f ≠ 0) : ∃ k, fourierT f k ≠ 0 := by
  by_contra! h
  apply hf
  apply fourierT_injective
  funext k
  rw [h]
  simp [fourierT]

def blockProduct (ρ : Plane → ℝ) (u w : Spectrum) (p : ℕ × ℕ) :=
  block ρ p.1 u * block ρ p.2 w

namespace Cutoff
variable (h : Cutoff ρ)
include h

theorem product_interacts {u w : Spectrum} {p : ℕ × ℕ}
    (hn : block ρ l (fourierT (blockProduct ρ u w p)) ≠ 0) : Interacts p.1 p.2 l := by
  obtain ⟨k,hk⟩ := fourierT_nonzero hn
  rw [h.block_coeff, blockProduct, fourierT_mul_finite (h.block_support _ _)] at hk
  obtain ⟨hl,hs⟩ := mul_ne_zero_iff.mp hk
  obtain ⟨r,_,hr⟩ := exists_ne_zero_of_sum_ne_zero hs
  rw [h.block_coeff,h.block_coeff] at hr
  obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp hr
  exact levels_interact (h.band_level (k := r) (by exact_mod_cast (mul_ne_zero_iff.mp hi).1))
    (h.band_level (k := k-r) (by exact_mod_cast (mul_ne_zero_iff.mp hj).1))
    (h.band_level (k := k) (by exact_mod_cast hl))
    (by simpa using freqLen_add r (k-r)) (freqLen_sub _ _)

theorem grid_product_interacts (hi : i ∈ gridLevels N) (hj : j ∈ gridLevels N)
    (hl : l ∈ gridLevels N) {f g : Grid N → ℂ}
    (hn : gridBlock ρ l (gridBlock ρ i f * gridBlock ρ j g) ≠ 0) : Interacts i j l := by
  obtain ⟨x,hx⟩ := dft_nonzero hn
  rw [gridBlock, gridOp_dft] at hx
  obtain ⟨hk,hs⟩ := mul_ne_zero_iff.mp hx
  have he (a b : Grid N → ℂ) :
      dft (a*b) x = ∑ y, dft a y * dft b (x-y) := dft_product _ _ _
  rw [he] at hs
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hs
  rw [gridBlock,gridBlock,gridOp_dft,gridOp_dft] at hy
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hy
  exact levels_interact (h.grid_level y hi (by exact_mod_cast (mul_ne_zero_iff.mp h1).1))
    (h.grid_level (x-y) hj (by exact_mod_cast (mul_ne_zero_iff.mp h2).1))
    (h.grid_level x hl (by exact_mod_cast hk))
    (by simpa using folded_triangle y (x-y)) (folded_sub _ _)

end Cutoff
end Kawasaki
