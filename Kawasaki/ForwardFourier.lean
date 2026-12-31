import Kawasaki.SmoothDiff

/-! Discrete integration by parts at every order, on the full frequency square. -/
open Finset Real
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki
variable {N : ℕ}

def freqLen (k : Frequency) : ℝ := √((k.1:ℝ)^2 + (k.2:ℝ)^2)

@[simp] theorem freqLen_sq (k : Frequency) :
    freqLen k ^ 2 = (k.1:ℝ)^2 + (k.2:ℝ)^2 := Real.sq_sqrt (by positivity)

theorem freqLen_nonneg (k : Frequency) : 0 ≤ freqLen k := Real.sqrt_nonneg _

theorem coord_le_freqLen (k : Frequency) (i : Fin 2) :
    |(coord k i:ℝ)| ≤ freqLen k := by
  apply le_of_sq_le_sq _ (freqLen_nonneg k)
  rw [sq_abs, freqLen_sq, coord]
  split
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem large_axis (k : Frequency) :
    ∃ i, freqLen k ≤ 2 * |(coord k i:ℝ)| := by
  rcases le_total ((k.1:ℝ)^2) ((k.2:ℝ)^2) with h|h
  · refine ⟨1, le_of_sq_le_sq ?_ (by positivity)⟩
    rw [freqLen_sq, mul_pow, sq_abs]
    simp only [coord, one_ne_zero, if_false]
    nlinarith [sq_nonneg (k.2:ℝ)]
  · refine ⟨0, le_of_sq_le_sq ?_ (by positivity)⟩
    rw [freqLen_sq, mul_pow, sq_abs]
    simp only [coord, if_true]
    nlinarith [sq_nonneg (k.1:ℝ)]

theorem shift_sum (v k : Grid N) (f : Grid N → ℝ) :
    ∑ x, (f (x+v) : ℂ) * conj (mode k x) =
      mode k v * ∑ x, (f x : ℂ) * conj (mode k x) := by
  rw [← Equiv.sum_comp (Equiv.subRight v) (fun x => (f (x+v) : ℂ) * conj (mode k x)),
    mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.subRight_apply, sub_add_cancel, mode_sub, map_mul, starRingEnd_self_apply]
  ring

theorem forward_fourier (v k : Grid N) (f : Grid N → ℝ) (m : ℕ) :
    rawFT (fun x => (forward v f m x : ℂ)) k =
      (mode k v - 1)^m * rawFT (fun x => (f x : ℂ)) k := by
  induction m with
  | zero => simp [forward]
  | succ m ih =>
    simp only [rawFT, forward, Complex.ofReal_sub, sub_mul, sum_sub_distrib] at *
    rw [shift_sum, ← sub_one_mul, ih, pow_succ']
    ring

theorem forward_fourier_le (v k : Grid N) (f : Grid N → ℝ) (m : ℕ) :
    ‖mode k v - 1‖^m * ‖rawFT (fun x => (f x : ℂ)) k‖ ≤
      ∑ x, |forward v f m x| := by
  rw [← norm_pow, ← norm_mul, ← forward_fourier, rawFT]
  apply (norm_sum_le _ _).trans
  simp

theorem forward_decay {f : Grid N → ℝ} {m : ℕ} {B γ : ℝ}
    (h : ∀ i : Fin 2, ∑ x, |forward (axes N i) f m x| ≤ B*γ^m)
    (hγ : 0 < γ) {k : Frequency} (hk : InBox N k) :
    (2 * (mesh N / γ * freqLen k)) ^ m *
      ‖rawFT (fun x => (f x : ℂ)) (index N k)‖ ≤ B := by
  obtain ⟨i,hi⟩ := large_axis k
  have he := mesh_pos N
  have hl : 2 * (mesh N / γ * freqLen k) * γ ≤ ‖mode (index N k) (axes N i) - 1‖ := by
    refine le_trans ?_ (mode_diff_lower hk i)
    rw [show 2 * (mesh N / γ * freqLen k) * γ = 2 * mesh N * freqLen k by field_simp]
    linarith [mul_le_mul_of_nonneg_left hi he.le]
  have hx := freqLen_nonneg k
  apply le_of_mul_le_mul_right _ (pow_pos hγ m)
  rw [mul_right_comm, ← mul_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl m)
    (norm_nonneg _)).trans ((forward_fourier_le _ _ _ _).trans (h i))

end Kawasaki
