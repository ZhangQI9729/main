import Kawasaki.Torus

/-! §2. The actual smooth-cutoff multipliers, their support, and their
Littlewood–Paley decomposition, including the lowest block. -/
open Finset Real
open scoped ContDiff
noncomputable section
namespace Kawasaki

structure Cutoff (ρ : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  nonneg : ∀ x, 0 ≤ ρ x
  anti : ∀ x y : Plane, x.1^2+x.2^2 ≤ y.1^2+y.2^2 → ρ y ≤ ρ x
  inside : ∀ x : Plane, x.1^2+x.2^2 ≤ 1 → ρ x = 1
  outside : ∀ x : Plane, 4 ≤ x.1^2+x.2^2 → ρ x = 0

def cutSymbol (ρ : Plane → ℝ) (J : ℝ) (k : Frequency) :=
  ρ (samplePoint J⁻¹ k)

def band (ρ : Plane → ℝ) : ℕ → Frequency → ℝ
  | 0 => cutSymbol ρ 1
  | j+1 => fun k => cutSymbol ρ (2^(j+1)) k - cutSymbol ρ (2^j) k

def block (ρ : Plane → ℝ) (j : ℕ) (u : Spectrum) :=
  trigSum (freqBox (2^(j+1))) (fun k => band ρ j k * u k)

def cutSpectrum (ρ : Plane → ℝ) (J : ℝ) (u : Spectrum) : Spectrum :=
  fun k => cutSymbol ρ J k * u k

variable {ρ : Plane → ℝ} {k : Frequency} {J : ℝ} {j N : ℕ}

theorem sample_sq (t : ℝ) (k : Frequency) :
    (samplePoint t k).1^2 + (samplePoint t k).2^2 = t^2 * freqLen k^2 := by
  rw [freqLen_sq]; simp only [samplePoint, mul_pow, mul_add]

theorem freqLen_box (hk : InBox N k) : freqLen k ≤ 2*(N:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [freqLen_sq]
  have h1 : |(k.1:ℝ)| ≤ N := by rw [int_abs_cast]; exact_mod_cast hk.1
  have h2 : |(k.2:ℝ)| ≤ N := by rw [int_abs_cast]; exact_mod_cast hk.2
  have h1' := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h2' := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h1' h2'
  nlinarith [sq_nonneg (N:ℝ)]

theorem inBox_of_freqLen (hk : freqLen k ≤ (N:ℝ)) : InBox N k := by
  have h1 := (coord_le_freqLen k 0).trans hk
  have h2 := (coord_le_freqLen k 1).trans hk
  simp only [coord, if_true, one_ne_zero, if_false, int_abs_cast, Nat.cast_le] at h1 h2
  exact ⟨h1,h2⟩

namespace Cutoff
variable (h : Cutoff ρ)
include h

theorem one (hJ : 0 < J) (hk : freqLen k ≤ J) : cutSymbol ρ J k = 1 := by
  apply h.inside
  rw [sample_sq, inv_pow, inv_mul_le_iff₀ (by positivity : 0 < J^2), mul_one]
  exact pow_le_pow_left₀ (freqLen_nonneg k) hk _

theorem zero (hJ : 0 < J) (hk : 2*J ≤ freqLen k) : cutSymbol ρ J k = 0 := by
  apply h.outside
  rw [sample_sq, inv_pow, le_inv_mul_iff₀ (by positivity : 0 < J^2)]
  linarith [pow_le_pow_left₀ (by positivity) hk 2]

theorem band_upper (hk : 2*(2:ℝ)^j ≤ freqLen k) : band ρ j k = 0 := by
  cases j with
  | zero => rw [band, h.zero zero_lt_one (by simpa using hk)]
  | succ j =>
    have ht : 0 < (2:ℝ)^j := by positivity
    simp only [band]
    rw [h.zero (by positivity) hk, h.zero (by positivity) (by
      rw [pow_succ] at hk; linarith), sub_zero]

theorem band_lower (hk : freqLen k ≤ (2:ℝ)^j) : band ρ (j+1) k = 0 := by
  simp only [band]
  rw [h.one (by positivity) (by rw [pow_succ]; linarith [freqLen_nonneg k]),
    h.one (by positivity) hk, sub_self]

theorem band_mem (hk : band ρ j k ≠ 0) : k ∈ freqBox (2^(j+1)) := by
  have ht : freqLen k < 2*(2:ℝ)^j := lt_of_not_ge (fun h' => hk (h.band_upper h'))
  apply mem_freqBox.mpr
  apply inBox_of_freqLen
  push_cast; rw [pow_succ']; exact ht.le

theorem block_coeff (j : ℕ) (u : Spectrum) (k : Frequency) :
    fourierT (block ρ j u) k = band ρ j k * u k := by
  rw [block, fourierT_sum]
  split
  · rfl
  · rename_i hk
    have hz := not_ne_iff.mp (mt (h.band_mem (k := k) (j := j)) hk)
    simp [hz]

end Cutoff

theorem band_sum (ρ : Plane → ℝ) (j : ℕ) (k : Frequency) :
    ∑ l ∈ range (j+1), band ρ l k = cutSymbol ρ (2^j) k := by
  induction j with
  | zero => simp [band]
  | succ j ih => rw [sum_range_succ, ih, band]; ring

end Kawasaki
