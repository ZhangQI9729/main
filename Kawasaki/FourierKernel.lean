import Kawasaki.Fourier
import Kawasaki.Grid

/-! Real Fourier waves and the multiplier of an even translation-invariant Kac kernel. -/
open Finset Complex
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki
variable {N : ℕ}

/-- Varying c includes both sine and cosine, and hence every real Fourier test. -/
def wave (k : Grid N) (c : ℂ) (x : Grid N) := (c * mode k x).re

theorem wave_abs (k : Grid N) (c : ℂ) (x : Grid N) : |wave k c x| ≤ ‖c‖ :=
  (Complex.abs_re_le_norm _).trans (by rw [norm_mul, mode_norm, mul_one])

namespace Kac
variable (K : Kac (Grid N))

def symbol (k : Grid N) := ∑ x, K.K 0 x * (mode k x).re

@[simp] theorem symbol_zero : K.symbol 0 = 1 := by simp [symbol, K.mass]

theorem symbol_le (k : Grid N) : |K.symbol k| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (K.mass 0).le)
  refine sum_le_sum fun x _ => ?_
  rw [abs_mul, abs_of_nonneg (K.nonneg _ _)]
  exact mul_le_of_le_one_right (K.nonneg _ _)
    ((Complex.abs_re_le_norm _).trans (mode_norm k x).le)

theorem even (h : K.TranslationInvariant) (x : Grid N) : K.K 0 (-x) = K.K 0 x := by
  rw [← h 0 (-x) x, zero_add, neg_add_cancel, K.symm]

theorem symbol_complex (h : K.TranslationInvariant) (k : Grid N) :
    (K.symbol k : ℂ) = ∑ x, (K.K 0 x : ℂ) * mode k x := by
  have he : conj (∑ x, (K.K 0 x : ℂ) * mode k x) = ∑ x, (K.K 0 x : ℂ) * mode k x := by
    rw [map_sum, ← Equiv.sum_comp (Equiv.neg (Grid N)) (fun x => (K.K 0 x : ℂ)*mode k x)]
    simp only [map_mul, Complex.conj_ofReal, Equiv.neg_apply, K.even h, mode_neg]
  rw [Complex.conj_eq_iff_re] at he
  refine Eq.trans ?_ he
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, symbol]

theorem symbol_dft (h : K.TranslationInvariant) (k : Grid N) :
    (K.symbol k : ℂ) = (Fintype.card (Grid N) : ℂ) * dft (fun x => (K.K 0 x : ℂ)) k := by
  have hn : (Fintype.card (Grid N) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [dft, mul_div_cancel₀ _ hn, rawFT, K.symbol_complex h]
  rw [← Equiv.sum_comp (Equiv.neg (Grid N)) (fun x => (K.K 0 x : ℂ)*mode k x)]
  simp only [Equiv.neg_apply, K.even h, mode_neg]

theorem apply_wave (h : K.TranslationInvariant) (k : Grid N) (c : ℂ) (x : Grid N) :
    K.apply (wave k c) x = K.symbol k * wave k c x := by
  have he : K.symbol k * wave k c x = ((K.symbol k : ℂ) * (c * mode k x)).re := by
    simp [Complex.mul_re, wave]
  rw [he, K.symbol_complex h, sum_mul, Complex.re_sum]
  unfold apply
  rw [← Equiv.sum_comp (Equiv.addRight x) (fun y => K.K x y * wave k c y)]
  refine sum_congr rfl fun y _ => ?_
  have hxy : K.K x (y+x) = K.K 0 y := by simpa using h 0 y x
  simp only [Equiv.coe_addRight, hxy, wave, mode_add, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem dft_apply (h : K.TranslationInvariant) (f : Grid N → ℝ) (k : Grid N) :
    dft (fun x => (K.apply f x : ℂ)) k =
      (K.symbol k : ℂ) * dft (fun x => (f x : ℂ)) k := by
  have he : (fun x => (K.apply f x : ℂ)) =
      convGrid (fun x => (K.K 0 x : ℂ)) (fun x => (f x : ℂ)) := by
    funext x
    simp only [apply, convGrid, Complex.ofReal_sum, Complex.ofReal_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [← h 0 (x-y) y, zero_add, sub_add_cancel, K.symm]
  rw [he, dft_convolution, K.symbol_dft h, dft, dft, mul_div_cancel₀ _
    (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card (Grid N) : ℂ) ≠ 0)]

theorem one_sub_symbol (k : Grid N) :
    1 - K.symbol k = ∑ x, K.K 0 x * (1 - (mode k x).re) := by
  simp only [symbol, mul_sub, mul_one, sum_sub_distrib, K.mass]

end Kac
end Kawasaki

