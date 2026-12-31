import Kawasaki.Representatives
import Kawasaki.CosTaylor

/-! §2, l:kac, e:exp. Symmetry cancels the mixed term in the quadratic form.
This estimate uses only the support, the reflection and the coordinate swap. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {N : ℕ}

def scaledFirst (γ : ℝ) (x : Grid N) : ℝ := γ * (centered x).1
def scaledSecond (γ : ℝ) (x : Grid N) : ℝ := γ * (centered x).2

def flipFirst (N : ℕ) : Equiv.Perm (Grid N) :=
  Equiv.prodCongr (Equiv.neg _) (Equiv.refl _)

@[simp] theorem scaledFirst_flip (γ : ℝ) (x : Grid N) :
    scaledFirst γ (flipFirst N x) = -scaledFirst γ x := by
  unfold scaledFirst centered
  change γ * ((-x.1).valMinAbs:ℝ) = _
  rw [ZMod.valMinAbs_neg_of_ne_half (by omega : 2*x.1.val ≠ 2*N+1)]
  push_cast; ring

@[simp] theorem scaledSecond_flip (γ : ℝ) (x : Grid N) :
    scaledSecond γ (flipFirst N x) = scaledSecond γ x := rfl

def freqDot (k : Frequency) (γ : ℝ) (x : Grid N) :=
  (2*π*k.1) * scaledFirst γ x + (2*π*k.2) * scaledSecond γ x

theorem mode_scaled (k : Frequency) {γ : ℝ} (hγ : γ ≠ 0) (x : Grid N) :
    (mode (index N k) x).re = cos (mesh N / γ * freqDot k γ x) := by
  rw [mode_re]
  congr 1
  unfold freqDot scaledFirst scaledSecond
  field_simp

theorem dot_bound (k : Frequency) (γ : ℝ) (x : Grid N) :
    freqDot k γ x ^ 2 ≤ omega k * (scaledFirst γ x ^ 2 + scaledSecond γ x ^ 2) := by
  unfold freqDot
  rw [omega_eq]
  linarith only [sq_nonneg (2*π*k.1*scaledSecond γ x - 2*π*k.2*scaledFirst γ x)]

namespace Kac
variable (K : Kac (Grid N)) (γ : ℝ)

def Isotropic : Prop :=
  (∀ x : Grid N, K.K 0 (x.2,x.1) = K.K 0 x) ∧
  ∀ x, K.K 0 (flipFirst N x) = K.K 0 x

def Supported (R : ℝ) : Prop :=
  ∀ x, K.K 0 x ≠ 0 → scaledFirst γ x ^ 2 + scaledSecond γ x ^ 2 ≤ R^2

def secondMoment := ∑ x, K.K 0 x * scaledFirst γ x ^ 2

theorem second_swap (h : K.Isotropic) :
    ∑ x, K.K 0 x * scaledSecond γ x ^ 2 = K.secondMoment γ := by
  conv_rhs =>
    unfold secondMoment
    rw [← Equiv.sum_comp (Equiv.prodComm _ _) (fun x => K.K 0 x * scaledFirst γ x ^ 2)]
  refine sum_congr rfl fun x _ => ?_
  change _ = K.K 0 (x.2,x.1) * scaledSecond γ x ^ 2
  rw [h.1 x]

theorem second_mixed (h : K.Isotropic) :
    ∑ x, K.K 0 x * scaledFirst γ x * scaledSecond γ x = 0 := by
  have he := Equiv.sum_comp (flipFirst N)
    (fun x => K.K 0 x * scaledFirst γ x * scaledSecond γ x)
  simp only [h.2, scaledFirst_flip, scaledSecond_flip, mul_neg, neg_mul, sum_neg_distrib] at he
  linarith

theorem freq_second (h : K.Isotropic) (k : Frequency) :
    ∑ x, K.K 0 x * freqDot k γ x ^ 2 = K.secondMoment γ * omega k := by
  calc
    _ = (2*π*k.1)^2 * K.secondMoment γ +
        (2*π*k.2)^2 * (∑ x, K.K 0 x * scaledSecond γ x ^ 2) +
        2*(2*π*k.1)*(2*π*k.2) * (∑ x, K.K 0 x * scaledFirst γ x * scaledSecond γ x) := by
      simp only [secondMoment, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      unfold freqDot
      ring
    _ = _ := by rw [K.second_swap γ h, K.second_mixed γ h, omega_eq]; ring

theorem symbol_expansion (h : K.Isotropic) (hγ : γ ≠ 0) {R : ℝ}
    (hs : K.Supported γ R) (k : Frequency) :
    |1 - K.symbol (index N k) -
      K.secondMoment γ / 2 * (mesh N/γ)^2 * omega k| ≤
        (mesh N/γ)^4 * (omega k * R^2)^2 / 24 := by
  let ell := mesh N/γ
  have ht : K.secondMoment γ / 2 * ell^2 * omega k =
      ∑ x, K.K 0 x * ((ell * freqDot k γ x)^2/2) := by
    rw [show K.secondMoment γ / 2 * ell^2 * omega k =
      (ell^2/2)*(K.secondMoment γ*omega k) by ring, ← K.freq_second γ h, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [K.one_sub_symbol, ht, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let E := ell^4 * (omega k * R^2)^2 / 24
  calc
    _ ≤ ∑ x, K.K 0 x * E := by
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (K.nonneg _ _)]
      by_cases hx : K.K 0 x = 0
      · rw [hx, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (K.nonneg 0 x)
      rw [mode_scaled k hγ x]
      refine (cos_fourth (ell * freqDot k γ x)).trans ?_
      have hd := (dot_bound k γ x).trans
        (mul_le_mul_of_nonneg_left (hs x hx) (omega_nonneg _))
      unfold E
      rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, mul_pow, mul_pow, ← pow_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg _) hd 2) (show (0:ℝ) ≤ ell^4 by positivity)) (by norm_num)
    _ = _ := by rw [← sum_mul, K.mass, one_mul]

end Kac
end Kawasaki

