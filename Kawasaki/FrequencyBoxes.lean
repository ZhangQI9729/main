import Kawasaki.KacLemma
import Mathlib.NumberTheory.Harmonic.Bounds

/-! §2, e:kacsums and e:kaclog. Exact counting on square shells. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {N : ℕ} {k : Frequency}

def freqBox (N : ℕ) : Finset Frequency :=
  Icc (-(N:ℤ)) (N:ℤ) ×ˢ Icc (-(N:ℤ)) (N:ℤ)

@[simp] theorem mem_freqBox : k ∈ freqBox N ↔ InBox N k := by
  simp only [freqBox, mem_product, mem_Icc, InBox]
  omega

theorem freqBox_mono {n : ℕ} (h : n ≤ N) : freqBox n ⊆ freqBox N := by
  intro k hk
  simp only [mem_freqBox, InBox] at *
  exact ⟨hk.1.trans h,hk.2.trans h⟩

theorem card_freqBox (N : ℕ) : (freqBox N).card = (2*N+1)^2 := by
  rw [freqBox, card_product, Int.card_Icc, ← sq]
  congr 1
  omega

@[simp] theorem freqBox_zero : freqBox 0 = {0} := by
  simp [freqBox]

theorem sum_centered {A : Type*} [AddCommMonoid A] (N : ℕ) (f : Frequency → A) :
    ∑ x : Grid N, f (centered x) = ∑ k ∈ freqBox N, f k :=
  sum_bij' (fun x _ => centered x) (fun k _ => index N k)
    (fun x _ => mem_freqBox.mpr (centered_mem x)) (fun _ _ => mem_univ _)
    (fun x _ => centered_cast x) (fun _ h => centered_index (mem_freqBox.mp h)) (fun _ _ => rfl)

theorem sum_index {A : Type*} [AddCommMonoid A] (N : ℕ) (f : Grid N → A) :
    ∑ x, f x = ∑ k ∈ freqBox N, f (index N k) := by
  simpa using sum_centered N (fun k => f (index N k))

def freqShell (j : ℕ) := freqBox (j+1) \ freqBox j

theorem card_shell (j : ℕ) : (freqShell j).card = 8*(j+1) := by
  rw [freqShell, card_sdiff_of_subset (freqBox_mono j.le_succ), card_freqBox, card_freqBox]
  rw [Nat.sub_eq_iff_eq_add (by gcongr; omega), Nat.succ_eq_add_one]
  ring

theorem int_abs_cast (z : ℤ) : |(z:ℝ)| = z.natAbs := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

theorem freqLen_shell {j : ℕ} (hk : k ∈ freqShell j) : (j:ℝ)+1 ≤ freqLen k := by
  have h := (mem_sdiff.mp hk).2
  simp only [mem_freqBox, InBox, not_and, not_le] at h
  by_cases h1 : k.1.natAbs ≤ j
  · apply le_trans _ (coord_le_freqLen k 1)
    simp only [coord, one_ne_zero, if_false, int_abs_cast]
    exact_mod_cast h h1
  · apply le_trans _ (coord_le_freqLen k 0)
    simp only [coord, if_true, int_abs_cast]
    exact_mod_cast Nat.lt_of_not_ge h1

@[simp] theorem freqLen_zero : freqLen 0 = 0 := by simp [freqLen]

theorem freqLen_pos (hk : k ≠ 0) : 0 < freqLen k := by
  have ht := freqLen_nonneg k
  by_contra! hn
  have h1 := (coord_le_freqLen k 0).trans hn
  have h2 := (coord_le_freqLen k 1).trans hn
  simp [coord] at h1 h2
  exact hk (Prod.ext h1 h2)

theorem sum_shells {A : Type*} [AddCommMonoid A] (N : ℕ) (f : Frequency → A) :
    ∑ k ∈ freqBox N, f k = f 0 + ∑ j ∈ range N, ∑ k ∈ freqShell j, f k := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [← sum_sdiff (f := f) (freqBox_mono n.le_succ), ih, sum_range_succ, freqShell, Nat.succ_eq_add_one]
    rw [add_comm, add_assoc]

theorem sum_shells_le (N : ℕ) (f : Frequency → ℝ) (u : ℕ → ℝ)
    (h : ∀ j k, k ∈ freqShell j → f k ≤ u j) :
    ∑ k ∈ freqBox N, f k ≤ f 0 + ∑ j ∈ range N, 8*((j:ℝ)+1) * u j := by
  rw [sum_shells]
  apply add_le_add le_rfl
  refine sum_le_sum fun j _ => ?_
  apply (sum_le_sum (s := freqShell j) fun k h' => h j k h').trans
  rw [sum_const, card_shell, nsmul_eq_mul]
  push_cast
  exact le_rfl

end Kawasaki
