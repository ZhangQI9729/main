import Kawasaki.RefreshMGF

/-! Adjoint Fourier row for a terminal linear functional of the
discrete convolution. Parseval controls its conditional variance. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}
variable {u : Spectrum} {m : ℤ} {n : ℕ}

def test (δ : ℝ) (u : Spectrum) (f : Grid N → ℝ) :=
  (∑ i ∈ freqBox N, u i * hat f i).re / δ

def row (N : ℕ) (δ : ℝ) (u : Spectrum) (x : Grid N) :=
  (dft (fun k => u (Kawasaki.centered k)) x).re / δ

def smooth (K : Kac (Grid N)) (u : Spectrum) (i : Frequency) :=
  u i * (K.symbol (index N i):ℂ)

def damp (K : Kac (Grid N)) (β t : ℝ) (u : Spectrum) (i : Frequency) :=
  u i * (factor K β t i:ℂ)

theorem row_formula (x : Grid N) (u : Spectrum) :
    dft (fun k => u (Kawasaki.centered k)) x =
    (∑ i ∈ freqBox N, u i * conj (mode (index N i) x)) / Fintype.card (Grid N) := by
  rw [dft,rawFT,sum_index]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [centered_index (mem_freqBox.mp hi),mode_symm]

theorem test_row (δ : ℝ) (u : Spectrum) (f : Grid N → ℝ) :
    test δ u f = ∑ x, f x * row N δ u x := by
  simp only [row,row_formula]
  simp only [test,hat,dft,rawFT,← mul_div_assoc,mul_sum,← sum_div]
  rw [sum_comm]
  simp only [Complex.div_natCast_re,Complex.re_sum,← mul_div_assoc,mul_sum,← sum_div]
  congr 1
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem row_sq (hQ : Q = Fintype.card (Grid N)*δ^2) (u : Spectrum) :
    ∑ x, row N δ u x^2 ≤ (∑ i ∈ freqBox N, ‖u i‖^2) / Q := by
  simp only [row,div_pow,← sum_div]
  rw [hQ,← div_div,← sum_centered,parseval (fun k : Grid N => u (Kawasaki.centered k))]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (sq_nonneg _)
  exact sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))

theorem row_small (hd : 0 < δ)
    (hs : ∑ i ∈ freqBox N, ‖u i‖ ≤ Fintype.card (Grid N)*δ/4)
    (x : Grid N) : |row N δ u x| ≤ 1/4 := by
  have hn : (0:ℝ) < Fintype.card (Grid N) := by positivity
  rw [row,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  apply (Complex.abs_re_le_norm _).trans
  rw [row_formula,norm_div,Complex.norm_natCast,div_le_iff₀ hn]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Complex.norm_conj,mode_norm,mul_one]
  linarith

theorem smooth_small (hd : 0 < δ) (hu : ∀ i ∈ freqBox N, ‖u i‖ ≤ 1)
    (hs : ∑ k, |K.symbol k| ≤ Fintype.card (Grid N)*δ/4) (x : Grid N) :
    |row N δ (smooth K u) x| ≤ 1/4 := by
  apply row_small hd _ x
  rw [sum_index] at hs
  apply le_trans _ hs
  apply sum_le_sum
  intro i hi
  simp only [smooth,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (hu i hi)

theorem test_step (hk : K.TranslationInvariant) (β t δ : ℝ) (u : Spectrum)
    (σ τ : Config (Grid N)) (z : Grid N → ℝ) :
    test δ u (nextZ K β t σ τ z) =
      test δ (damp K β t u) z + ∑ x, innovation K β t σ τ x * row N δ (smooth K u) x := by
  rw [← test_row]
  unfold nextZ test
  simp only [hat_add,hat_apply hk,hat_lin hk,mul_add,sum_add_distrib,Complex.add_re,
    add_div,damp,smooth,mul_assoc]

end Kawasaki.Refresh
