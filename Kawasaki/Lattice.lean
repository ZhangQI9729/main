import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite canonical sectors and the heat-bath chain, §§1.1, 5.1 and 5.3. -/
open Finset
noncomputable section
namespace Kawasaki

abbrev Grid (N : ℕ) := ZMod (2 * N + 1) × ZMod (2 * N + 1)

theorem grid_card (N : ℕ) : Fintype.card (Grid N) = (2 * N + 1) ^ 2 := by
  simp [Grid, Fintype.card_prod, ZMod.card, sq]

abbrev Config (I : Type*) := I → Bool

variable {I : Type*}

def spin (σ : Config I) (x : I) : ℝ := if σ x then 1 else -1

theorem spin_cases (σ : Config I) (x : I) : spin σ x = 1 ∨ spin σ x = -1 := by
  unfold spin
  split <;> simp

@[simp] theorem spin_sq (σ : Config I) (x : I) : spin σ x ^ 2 = 1 := by
  rcases spin_cases σ x with h|h <;> rw [h] <;> norm_num

@[simp] theorem spin_abs (σ : Config I) (x : I) : |spin σ x| = 1 := by
  rcases spin_cases σ x with h|h <;> simp [h]

theorem spin_diff_le (σ : Config I) (x y : I) : |spin σ x - spin σ y| ≤ 2 := by
  simpa using (abs_sub (spin σ x) (spin σ y)).trans (show
    |spin σ x| + |spin σ y| ≤ 2 by simp; norm_num)

theorem spin_diff_sq (σ : Config I) (x y : I) :
    (spin σ x - spin σ y)^2 = 2 * (1 - spin σ x * spin σ y) := by
  nlinarith [spin_sq σ x, spin_sq σ y]

variable [Fintype I]

def mag (σ : Config I) : ℤ := ∑ x, if σ x then (1 : ℤ) else -1

theorem mag_real (σ : Config I) : (mag σ : ℝ) = ∑ i, spin σ i := by
  simp [mag, spin, Int.cast_ite]

theorem mag_count (σ : Config I) :
    mag σ = 2 * ((univ.filter (fun i => σ i)).card : ℤ) - Fintype.card I := by
  have h (x : I) : (if σ x then (1 : ℤ) else -1) = 2 * (if σ x then 1 else 0) - 1 := by
    split <;> norm_num
  simp_rw [mag, h, sum_sub_distrib, ← mul_sum, ← sum_filter]
  simp

theorem sector_nonempty (m : ℤ) (hm : |m| ≤ (Fintype.card I : ℤ))
    (hp : m ≡ (Fintype.card I : ℤ) [ZMOD 2]) :
    ∃ σ : Config I, mag σ = m := by
  have hmod : m % 2 = (Fintype.card I : ℤ) % 2 := hp
  obtain ⟨hl, hu⟩ := abs_le.mp hm
  let k := ((m + Fintype.card I) / 2).toNat
  have hk : k ≤ (univ : Finset I).card := by rw [card_univ]; unfold k; omega
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq hk
  classical
  refine ⟨fun i => decide (i ∈ s), ?_⟩
  rw [mag_count]
  simp only [decide_eq_true_eq, filter_mem_eq_inter, univ_inter, hs]
  unfold k
  omega

structure Kac (I : Type*) [Fintype I] where
  K : I → I → ℝ
  symm : ∀ i j, K i j = K j i
  diag : ∀ i, K i i = 0
  nonneg : ∀ i j, 0 ≤ K i j
  mass : ∀ i, ∑ j, K i j = 1

namespace Kac
variable (k : Kac I)

def apply (f : I → ℝ) (i : I) : ℝ := ∑ j, k.K i j * f j

def field (σ : Config I) := k.apply (spin σ)

def energy (σ : Config I) : ℝ := -(∑ i, spin σ i * k.field σ i) / 2

theorem apply_symm (f g : I → ℝ) :
    ∑ i, f i * k.apply g i = ∑ j, g j * k.apply f j := by
  simp only [apply, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [k.symm i j]
  ring

theorem field_bound (σ : Config I) (x : I) : |k.field σ x| ≤ 1 := by
  unfold field apply
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_mul, spin_abs, mul_one, abs_of_nonneg (k.nonneg x _)] using
    (le_of_eq (k.mass x) : ∑ j, k.K x j ≤ 1)

theorem field_sum (σ : Config I) : ∑ x, k.field σ x = (mag σ : ℝ) := by
  simpa [field, apply, k.mass, mag_real] using k.apply_symm (fun _ => 1) (spin σ)

theorem rescaled_mean (σ : Config I) (δ : ℝ) :
    (∑ x, k.field σ x / δ) / Fintype.card I = (mag σ : ℝ) / (Fintype.card I * δ) := by
  rw [← sum_div, field_sum, div_div, mul_comm δ]

end Kac

variable [DecidableEq I]

def exch (x y : I) (σ : Config I) : Config I := σ ∘ Equiv.swap x y

omit [Fintype I] in
@[simp] theorem exch_exch (x y : I) (σ : Config I) : exch x y (exch x y σ) = σ := by
  funext i
  simp [exch]

def swapCfg (x y : I) : Equiv.Perm (Config I) :=
  ⟨exch x y, exch x y, exch_exch x y, exch_exch x y⟩

omit [Fintype I] in
@[simp] theorem spin_exch (x y z : I) (σ : Config I) :
    spin (exch x y σ) z = spin σ (Equiv.swap x y z) := rfl

@[simp] theorem mag_exch (x y : I) (σ : Config I) : mag (exch x y σ) = mag σ :=
  Equiv.sum_comp (Equiv.swap x y) (fun i => if σ i then (1 : ℤ) else -1)

theorem exchange_linear (f : I → ℝ) (x y : I) (σ : Config I) :
    (∑ i, spin (exch x y σ) i * f i) - (∑ i, spin σ i * f i) =
      (spin σ x - spin σ y) * (f y - f x) := by
  have point (i : I) : spin (exch x y σ) i * f i - spin σ i * f i =
      (if i = y then (spin σ x - spin σ y) * f y else 0) -
      (if i = x then (spin σ x - spin σ y) * f x else 0) := by
    rw [spin_exch, Equiv.swap_apply_def]
    by_cases hi : i = x
    · subst i
      by_cases h : x = y
      · subst y; simp
      · simp [h]; ring
    · by_cases hj : i = y
      · subst i; simp [hi]; ring
      · simp [hi,hj]
  rw [← sum_sub_distrib]
  simp_rw [point, sum_sub_distrib]
  simp [mul_sub]

namespace Kac
variable (k : Kac I)

def corrected (σ : Config I) (x y : I) : ℝ :=
  k.field σ x - k.field σ y + k.K x y * (spin σ x - spin σ y)

theorem field_exch (x y z : I) (σ : Config I) :
    k.field (exch x y σ) z - k.field σ z =
      (spin σ x - spin σ y) * (k.K z y - k.K z x) := by
  simpa only [field, apply, mul_comm (k.K z _)] using exchange_linear (k.K z) x y σ

theorem corrected_exch (x y : I) (σ : Config I) :
    k.corrected (exch x y σ) x y = k.corrected σ x y := by
  have hx := k.field_exch x y x σ
  have hy := k.field_exch x y y σ
  rw [k.diag x] at hx
  rw [k.diag y, k.symm y x] at hy
  simp only [corrected, spin_exch, Equiv.swap_apply_left, Equiv.swap_apply_right]
  linarith

theorem energy_exch (x y : I) (σ : Config I) :
    k.energy (exch x y σ) - k.energy σ = (spin σ x - spin σ y) * k.corrected σ x y := by
  have h₁ := exchange_linear (k.field σ) x y σ
  have h₂ := exchange_linear (k.field (exch x y σ)) x y σ
  have h₃ : ∑ i, spin σ i * k.field (exch x y σ) i =
      ∑ j, spin (exch x y σ) j * k.field σ j := k.apply_symm _ _
  have hx := k.field_exch x y x σ
  have hy := k.field_exch x y y σ
  rw [k.diag x] at hx
  rw [k.diag y, k.symm y x] at hy
  unfold energy corrected
  linear_combination -h₁ / 2 - h₂ / 2 - h₃ / 2 +
    (spin σ x - spin σ y) * (hx - hy) / 2

theorem energy_exch_bound (x y : I) (σ : Config I) :
    |k.energy (exch x y σ) - k.energy σ| ≤ 4 := by
  have hj : 2 * k.corrected σ x y =
      (k.field σ x - k.field σ y) + (k.field (exch x y σ) x - k.field (exch x y σ) y) := by
    have hx := k.field_exch x y x σ
    have hy := k.field_exch x y y σ
    rw [k.diag x] at hx
    rw [k.diag y, k.symm y x] at hy
    unfold corrected
    linarith
  have h (τ : Config I) : |k.field τ x - k.field τ y| ≤ 2 := by
    exact (abs_sub _ _).trans (by linarith [k.field_bound τ x, k.field_bound τ y])
  have hc : |k.corrected σ x y| ≤ 2 := by
    have ha := abs_add_le (k.field σ x - k.field σ y)
      (k.field (exch x y σ) x - k.field (exch x y σ) y)
    rw [← hj, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at ha
    linarith [h σ, h (exch x y σ)]
  rw [energy_exch, abs_mul]
  exact (mul_le_mul (spin_diff_le σ x y) hc (abs_nonneg _) (by norm_num)).trans (by norm_num)

end Kac
end Kawasaki
