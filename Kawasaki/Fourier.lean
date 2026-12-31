import Kawasaki.ScalePowers
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! §2. Normalized two-dimensional DFT on the odd grid, using the actual
characters exp(2πi k·x/(2N+1)). The residue indexing implements aliasing. -/
open Finset Complex
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki
abbrev Frequency := ℤ × ℤ

def index (N : ℕ) (k : Frequency) : Grid N := (k.1, k.2)
variable {N : ℕ}

def mode (k x : Grid N) : ℂ := ZMod.stdAddChar (k.1*x.1 + k.2*x.2)

theorem mode_formula (N : ℕ) (k x : Frequency) :
    mode (index N k) (index N x) =
      Complex.exp (2 * Real.pi * I * ((k.1*x.1+k.2*x.2 : ℤ) : ℂ) / (↑(2*N+1:ℕ) : ℂ)) := by
  rw [← ZMod.stdAddChar_coe (N := 2*N+1)]
  simp [mode, index]

theorem mode_symm (k x : Grid N) : mode k x = mode x k := by
  unfold mode
  rw [mul_comm k.1, mul_comm k.2]

@[simp] theorem mode_zero (k : Grid N) : mode k 0 = 1 := by
  simp [mode, AddChar.map_zero_eq_one]

@[simp] theorem mode_zero_left (x : Grid N) : mode 0 x = 1 := by
  rw [mode_symm, mode_zero]

@[simp] theorem mode_norm (k x : Grid N) : ‖mode k x‖ = 1 :=
  Circle.norm_coe _

theorem mode_add (k x y : Grid N) : mode k (x+y) = mode k x * mode k y := by
  unfold mode
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  ring

theorem mode_add_left (k l x : Grid N) : mode (k+l) x = mode k x * mode l x := by
  rw [mode_symm, mode_add, mode_symm x k, mode_symm x l]

@[simp] theorem mode_neg (k x : Grid N) : mode k (-x) = conj (mode k x) := by
  rw [← Complex.inv_eq_conj (mode_norm _ _)]
  simp only [mode, Prod.fst_neg, Prod.snd_neg, mul_neg, ← neg_add,
    AddChar.map_neg_eq_inv]

@[simp] theorem mode_neg_left (k x : Grid N) : mode (-k) x = conj (mode k x) := by
  rw [mode_symm, mode_neg, mode_symm]

theorem mode_sub (k x y : Grid N) : mode k (x-y) = mode k x * conj (mode k y) := by
  rw [sub_eq_add_neg, mode_add, mode_neg]

theorem mode_sub_left (k l x : Grid N) : mode (k-l) x = mode k x * conj (mode l x) := by
  rw [sub_eq_add_neg, mode_add_left, mode_neg_left]

theorem mode_nontrivial {k : Grid N} (hk : k ≠ 0) : ∃ x, mode k x ≠ 1 := by
  by_contra! h
  apply hk
  have h0 (x : Grid N) : k.1*x.1 + k.2*x.2 = 0 := ZMod.injective_stdAddChar
    ((h x).trans (AddChar.map_zero_eq_one _).symm)
  exact Prod.ext (by simpa using h0 (1,0)) (by simpa using h0 (0,1))

theorem mode_sum (k : Grid N) :
    ∑ x, mode k x = if k = 0 then (Fintype.card (Grid N) : ℂ) else 0 := by
  split
  · rename_i h; simp [h]
  · rename_i h
    obtain ⟨a, ha⟩ := mode_nontrivial h
    have he : ∑ x, mode k (x+a) = ∑ x, mode k x := Equiv.sum_comp (Equiv.addRight a) _
    simp_rw [mode_add, ← sum_mul] at he
    by_contra hn
    exact ha (mul_left_cancel₀ hn (he.trans (mul_one _).symm))

theorem mode_orthogonal (k l : Grid N) :
    ∑ x, mode k x * conj (mode l x) =
      if k = l then (Fintype.card (Grid N) : ℂ) else 0 := by
  simp_rw [← mode_sub_left, mode_sum, sub_eq_zero]

def rawFT (f : Grid N → ℂ) (k : Grid N) := ∑ x, f x * conj (mode k x)

def dft (f : Grid N → ℂ) (k : Grid N) := rawFT f k / Fintype.card (Grid N)

theorem dft_mode (k l : Grid N) :
    dft (mode k) l = if k = l then 1 else 0 := by
  have h : (Fintype.card (Grid N) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [dft, rawFT, mode_orthogonal]
  split
  · exact div_self h
  · exact zero_div _

theorem dft_inversion (f : Grid N → ℂ) (x : Grid N) :
    (∑ k, dft f k * mode k x) = f x := by
  have h : (Fintype.card (Grid N) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he (k y : Grid N) : f y * conj (mode k y) * mode k x = f y * mode (x-y) k := by
    rw [mode_symm k y, mode_symm k x, mode_sub_left]
    ring
  simp only [dft, rawFT, div_mul_eq_mul_div, ← sum_div, sum_mul, he]
  rw [sum_comm]
  simp_rw [← mul_sum, mode_sum, sub_eq_zero]
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true, mul_div_cancel_right₀ _ h]

theorem dft_inner (f g : Grid N → ℂ) :
    (∑ x, f x * conj (g x)) / Fintype.card (Grid N) =
    ∑ k, dft f k * conj (dft g k) := by
  conv_lhs =>
    arg 1
    arg 2
    ext x
    rw [← dft_inversion f x]
  simp only [sum_mul]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun k _ => ?_
  change _ = dft f k * conj ((∑ x, g x * conj (mode k x)) / Fintype.card (Grid N))
  rw [map_div₀, map_natCast, map_sum]
  simp only [map_mul, starRingEnd_self_apply, ← mul_div_assoc, mul_sum]
  exact congrArg (· / (Fintype.card (Grid N) : ℂ)) (sum_congr rfl fun x _ => by ring)

theorem parseval (f : Grid N → ℂ) :
    (∑ x, ‖f x‖^2) / Fintype.card (Grid N) = ∑ k, ‖dft f k‖^2 := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
    Complex.mul_conj, Complex.normSq_eq_norm_sq] using dft_inner f f

def convGrid (f g : Grid N → ℂ) (x : Grid N) := ∑ y, f (x-y)*g y

theorem dft_convolution (f g : Grid N → ℂ) (k : Grid N) :
    dft (convGrid f g) k = rawFT f k * dft g k := by
  unfold dft
  rw [← mul_div_assoc]
  congr 1
  simp only [rawFT, convGrid, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [← sum_mul, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight y)
    (fun x => f (x-y)*g y*conj (mode k x)), sum_mul]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, mode_add, map_mul]
  ring

theorem dft_product (f g : Grid N → ℂ) (k : Grid N) :
    dft (fun x => f x * g x) k = ∑ l, dft f l * dft g (k-l) := by
  change (∑ x, f x * g x * conj (mode k x)) / Fintype.card (Grid N) = _
  conv_lhs =>
    arg 1
    arg 2
    ext x
    rw [← dft_inversion f x]
  simp only [sum_mul]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun l _ => ?_
  change _ = dft f l * ((∑ x, g x * conj (mode (k-l) x)) / Fintype.card (Grid N))
  rw [← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [mode_sub_left, map_mul, starRingEnd_self_apply]
  ring

end Kawasaki

