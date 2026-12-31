import Kawasaki.GridProductDual
import Kawasaki.TorusDuality

/-! §2, l:mult. The triangle inequalities for the folded frequency.
The two sides use centered integer representatives throughout. -/
open Real Finset
noncomputable section
namespace Kawasaki
variable {N : ℕ}

theorem freqLen_add (k l : Frequency) : freqLen (k+l) ≤ freqLen k + freqLen l := by
  let d := (k.1:ℝ)*l.1 + (k.2:ℝ)*l.2
  have hk := freqLen_nonneg k
  have hl := freqLen_nonneg l
  have hd : d ≤ freqLen k * freqLen l := by
    apply le_of_sq_le_sq _ (mul_nonneg hk hl)
    rw [mul_pow,freqLen_sq,freqLen_sq]
    unfold d
    linarith only [sq_nonneg ((k.1:ℝ)*l.2 - (k.2:ℝ)*l.1)]
  apply le_of_sq_le_sq _ (add_nonneg hk hl)
  rw [freqLen_sq,add_sq, freqLen_sq,freqLen_sq,Prod.fst_add,Prod.snd_add]
  push_cast
  unfold d at hd
  linarith

theorem freqLen_sub (k l : Frequency) : freqLen (k-l) ≤ freqLen k + freqLen l := by
  simpa only [sub_eq_add_neg,freqLen_neg] using freqLen_add k (-l)

theorem folded_len (x y : Grid N) :
    freqLen (centered (x+y)) ≤ freqLen (centered x + centered y) := by
  have he (a b : ZMod (2*N+1)) :
      ((a+b).valMinAbs:ℝ)^2 ≤ (((a.valMinAbs+b.valMinAbs:ℤ):ℝ))^2 := by
    rw [← sq_abs, ← sq_abs (((a.valMinAbs+b.valMinAbs:ℤ):ℝ)),int_abs_cast,int_abs_cast]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast ZMod.natAbs_valMinAbs_add_le a b) 2
  apply le_of_sq_le_sq _ (freqLen_nonneg _)
  rw [freqLen_sq,freqLen_sq]
  exact add_le_add (he _ _) (he _ _)

theorem folded_triangle (x y : Grid N) :
    freqLen (centered (x+y)) ≤ freqLen (centered x) + freqLen (centered y) :=
  (folded_len x y).trans (freqLen_add _ _)

theorem folded_sub (x y : Grid N) :
    freqLen (centered (x-y)) ≤ freqLen (centered x) + freqLen (centered y) := by
  simpa only [sub_eq_add_neg,centered_neg,freqLen_neg] using folded_triangle x (-y)

theorem folded_reverse (x y : Grid N) :
    |freqLen (centered x) - freqLen (centered y)| ≤ freqLen (centered (x+y)) := by
  have h1 := folded_sub (x+y) y
  have h2 := folded_sub (x+y) x
  rw [add_sub_cancel_right] at h1
  rw [add_sub_cancel_left] at h2
  rw [abs_le]; constructor <;> linarith

def Interacts (i j l : ℕ) := j ≤ i+l+8 ∧ l ≤ max i j + 8

def AtLevel (i : ℕ) (k : Frequency) :=
  (2:ℝ)^i ≤ 2*(1+freqLen k) ∧ freqLen k ≤ 32*(2:ℝ)^i

variable {i j l : ℕ} {k q r : Frequency} {ρ : Plane → ℝ}

theorem levels_triangle (hi : AtLevel i k) (hj : AtLevel j q) (hl : AtLevel l r)
    (h : freqLen r ≤ freqLen k + freqLen q) : l ≤ max i j + 8 := by
  have h1 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_max_left i j)
  have h2 := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_max_right i j)
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  rw [pow_add]
  linarith [hi.2,hj.2,hl.1,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := max i j)]

theorem levels_interact (hi : AtLevel i k) (hj : AtLevel j q) (hl : AtLevel l r)
    (h : freqLen r ≤ freqLen k + freqLen q) (h' : freqLen q ≤ freqLen r + freqLen k) :
    Interacts i j l :=
  ⟨(levels_triangle hl hi hj h').trans (by omega),levels_triangle hi hj hl h⟩

theorem Cutoff.band_level (h : Cutoff ρ) (hk : band ρ i k ≠ 0) : AtLevel i k := by
  refine ⟨h.band_scale hk,?_⟩
  linarith [le_of_not_ge (mt h.band_upper hk),pow_pos (by norm_num : (0:ℝ) < 2) i]

theorem Cutoff.grid_level (h : Cutoff ρ) (x : Grid N) (hi : i ∈ gridLevels N)
    (hk : gridBand ρ N i (centered x) ≠ 0) : AtLevel i (centered x) := by
  refine ⟨?_,h.gridBand_extent (mem_freqBox.mpr (centered_mem x)) hi hk⟩
  cases i with
  | zero => rw [pow_zero]; linarith [freqLen_nonneg (centered x)]
  | succ i => rw [pow_succ]; linarith [h.gridBand_lower hi hk]

end Kawasaki
