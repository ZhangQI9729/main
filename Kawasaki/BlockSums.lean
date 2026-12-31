import Kawasaki.Dyadic

/-! Exact reconstruction on finite Fourier support. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {s : Finset Frequency} {u : Spectrum} {N : ℕ}

def covers (s : Finset Frequency) (u : Spectrum) := ∀ k, k ∉ s → u k = 0

theorem extension_covers (f : Grid N → ℂ) : covers (freqBox N) (fourierT (extension f)) := by
  intro k hk; rw [extension_coeff, if_neg hk]

theorem Cutoff.block_on (h : Cutoff ρ) (hu : covers s u) (j : ℕ) :
    block ρ j u = trigSum s (fun k => band ρ j k * u k) := by
  ext v
  rw [block, trigSum_eval, trigSum_eval]
  refine sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
  · exact fun k _ hk => by simp [hu k hk]
  · intro k _ hk
    have hz := not_ne_iff.mp (mt (h.band_mem (k := k) (j := j)) hk)
    simp [hz]

theorem Cutoff.reconstruct (h : Cutoff ρ) (hu : covers s u) (D : ℕ)
    (hs : ∀ k ∈ s, freqLen k ≤ (2:ℝ)^D) :
    ∑ j ∈ range (D+1), block ρ j u = trigSum s u := by
  ext v
  simp only [ContinuousMap.sum_apply, h.block_on hu, trigSum_eval]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_mul, ← sum_mul, ← Complex.ofReal_sum, band_sum, h.one (by positivity) (hs k hk),
    Complex.ofReal_one, one_mul]

theorem Cutoff.coeff_recover (h : Cutoff ρ) (u : Spectrum) (D : ℕ) {k : Frequency}
    (hk : freqLen k ≤ (2:ℝ)^D) :
    ∑ j ∈ range (D+1), fourierT (block ρ j u) k = u k := by
  simp only [h.block_coeff, ← sum_mul, ← Complex.ofReal_sum, band_sum,
    h.one (by positivity) hk, Complex.ofReal_one, one_mul]

def boxLevel (N : ℕ) := Nat.log 2 (2*N+1) + 1

theorem level_upper (N : ℕ) :
    (2:ℝ)^(boxLevel N + 1) ≤ 4 * (mesh N)⁻¹ := by
  have h := Nat.pow_log_le_self 2 (by omega : 2*N+1 ≠ 0)
  have h' : (2:ℝ)^Nat.log 2 (2*N+1) ≤ 2*N+1 := by exact_mod_cast h
  rw [mesh, inv_inv, boxLevel, pow_succ, pow_succ]
  linarith

theorem level_covers (N : ℕ) : ∀ k ∈ freqBox N, freqLen k ≤ (2:ℝ)^boxLevel N := by
  intro k hk
  have h : 2*N+1 < 2^boxLevel N := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  exact (freqLen_box (mem_freqBox.mp hk)).trans
    (by exact_mod_cast (show 2*N ≤ 2^boxLevel N by omega))

def modeLevel (k : Frequency) := boxLevel (max k.1.natAbs k.2.natAbs)

theorem modeLevel_covers (k : Frequency) : freqLen k ≤ (2:ℝ)^modeLevel k :=
  level_covers _ k (mem_freqBox.mpr ⟨le_max_left _ _,le_max_right _ _⟩)

theorem Cutoff.band_end (h : Cutoff ρ) {k : Frequency} {j : ℕ} (hj : modeLevel k < j) :
    band ρ j k = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    apply h.band_lower
    exact (modeLevel_covers _).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))

theorem Cutoff.extension_blocks (h : Cutoff ρ) (f : Grid N → ℂ) :
    ∑ j ∈ range (boxLevel N + 1), block ρ j (fourierT (extension f)) = extension f := by
  rw [h.reconstruct (extension_covers f) _ (level_covers N)]
  ext v
  rw [trigSum_eval]
  conv_rhs => rw [extension, trigSum_eval]
  exact sum_congr rfl fun k hk => by rw [extension_coeff, if_pos hk]

end Kawasaki
