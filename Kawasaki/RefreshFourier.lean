import Kawasaki.SampledRates
import Kawasaki.ConstrainedTanh

/-! Real-grid notation for the auxiliary one-step recursion.
All Fourier sums are over the original, odd grid. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}

def hat (u : Grid N → ℝ) (i : Frequency) := dft (fun x => (u x : ℂ)) (index N i)

theorem hat_zero (hf : ∑ x, f x = 0) : hat f 0 = 0 := by
  have hi : index N 0 = 0 := by simp [index]
  simp [hat,hi,dft,rawFT,← Complex.ofReal_sum,hf]

theorem hat_bound (hf : ∀ x, |f x| ≤ r) (i : Frequency) : ‖hat f i‖ ≤ r := by
  have hn : (0:ℝ) < Fintype.card (Grid N) := by positivity
  rw [hat,dft,norm_div,Complex.norm_natCast,div_le_iff₀ hn,rawFT]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Complex.norm_conj,mode_norm,mul_one,norm_eq_abs]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm] using
    sum_le_sum (s := univ) (fun x _ => hf x)

theorem hat_sq (f : Grid N → ℝ) :
    (∑ x, f x^2) / Fintype.card (Grid N) = ∑ i ∈ freqBox N, ‖hat f i‖^2 := by
  have h := parseval (fun x => (f x : ℂ))
  simp only [Complex.norm_real,norm_eq_abs,sq_abs] at h
  conv_rhs at h => rw [sum_index]
  exact h

theorem hat_inv (f : Grid N → ℝ) (x : Grid N) :
    ∑ i ∈ freqBox N, hat f i * mode (index N i) x = (f x : ℂ) := by
  have h := dft_inversion (fun j => (f j : ℂ)) x
  rw [sum_index] at h
  exact h

theorem hat_sup (f : Grid N → ℝ) (x : Grid N) :
    |f x| ≤ ∑ i ∈ freqBox N, ‖hat f i‖ := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,← hat_inv]
  exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul,mode_norm,mul_one])

theorem hat_add (f g : Grid N → ℝ) (i : Frequency) :
    hat (fun x => f x + g x) i = hat f i + hat g i := by
  simp only [hat,dft,rawFT,Complex.ofReal_add,add_mul,sum_add_distrib,add_div]

theorem hat_scale (r : ℝ) (f : Grid N → ℝ) (i : Frequency) :
    hat (fun x => r*f x) i = (r:ℂ)*hat f i := by
  simp only [hat,dft,rawFT,Complex.ofReal_mul,mul_assoc,← mul_sum,mul_div_assoc]

theorem hat_apply (hk : K.TranslationInvariant) (f : Grid N → ℝ) (i : Frequency) :
    hat (K.apply f) i = (K.symbol (index N i):ℂ)*hat f i := K.dft_apply hk f _

theorem apply_total (K : Kac (Grid N)) (f : Grid N → ℝ) :
    ∑ x, K.apply f x = ∑ x, f x := by
  simpa [Kac.apply,K.mass] using K.apply_symm (fun _ => 1) f

theorem apply_linear (K : Kac (Grid N)) (f g : Grid N → ℝ) (r : ℝ) (x : Grid N) :
    K.apply (fun i => r*f i + g i) x = r*K.apply f x + K.apply g x := by
  simp only [Kac.apply,mul_add,sum_add_distrib,mul_sum]
  exact congrArg (· + _) (sum_congr rfl fun i _ => by ring)

theorem apply_shift (K : Kac (Grid N)) (f : Grid N → ℝ) (r : ℝ) (x : Grid N) :
    K.apply (fun i => f i - r) x = K.apply f x - r := by
  simp only [Kac.apply,mul_sub,sum_sub_distrib,← sum_mul,K.mass,one_mul]

def lin (K : Kac (Grid N)) (β t : ℝ) (f : Grid N → ℝ) (x : Grid N) :=
  (1-t)*f x + t*β*K.apply f x

def factor (K : Kac (Grid N)) (β t : ℝ) (i : Frequency) :=
  1-t+t*β*K.symbol (index N i)

theorem hat_lin (hk : K.TranslationInvariant) (β t : ℝ) (f : Grid N → ℝ) (i : Frequency) :
    hat (lin K β t f) i = (factor K β t i:ℂ) * hat f i := by
  unfold lin factor
  rw [hat_add,hat_scale,hat_scale,hat_apply hk]
  push_cast
  ring

theorem lin_center (hf : ∑ x, f x = 0) (K : Kac (Grid N)) (β t : ℝ) :
    ∑ x, lin K β t f x = 0 := by
  simp only [lin,sum_add_distrib,← mul_sum,apply_total,hf,mul_zero,add_zero]

end Kawasaki.Refresh
