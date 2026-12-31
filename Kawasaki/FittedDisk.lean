import Kawasaki.RadiusGrid
import Kawasaki.RadiusWindow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth profile sampling the exact closed Fourier disk, including its boundary. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
namespace Chaos
variable {ρ : Plane → ℝ} {r : ℕ → ℝ} {J N : ℕ}

/-- At the lattice frequencies the width-one transition in squared length
contains no intermediate values. Only a fixed radius is used in the grid limit. -/
def diskProfile (ρ : Plane → ℝ) (r : ℕ → ℝ) (J : ℕ) : Plane → ℝ :=
  if 2 ≤ J then fun x => Real.smoothTransition
    ((⌊(r J)^2⌋₊:ℝ) + 1 - (J:ℝ)^2 * (x.1^2+x.2^2)) else ρ

theorem disk_cutoff (H : Cutoff ρ) (hr : unitRadii r) (J : ℕ) :
    Cutoff (diskProfile ρ r J) := by
  unfold diskProfile
  split
  · rename_i hJ
    have hj : (2:ℝ) ≤ J := by exact_mod_cast hJ
    obtain ⟨hl,hu⟩ := hr J
    have he : J^2 ≤ ⌊(r J)^2⌋₊ := Nat.le_floor (by push_cast; gcongr)
    have hh : (J:ℝ)^2 ≤ (⌊(r J)^2⌋₊:ℝ) := by exact_mod_cast he
    constructor
    · exact Real.smoothTransition.contDiff.comp (by fun_prop)
    · exact fun _ => Real.smoothTransition.nonneg _
    · intro x y hxy
      exact Real.smoothTransition.monotone (sub_le_sub_left
        (mul_le_mul_of_nonneg_left hxy (sq_nonneg (J:ℝ))) _)
    · intro x hx
      apply Real.smoothTransition.one_of_one_le
      nlinarith [mul_le_mul_of_nonneg_left hx (sq_nonneg (J:ℝ))]
    · intro x hx
      apply Real.smoothTransition.zero_of_nonpos
      have hc := pow_le_pow_left₀ (by linarith : 0 ≤ r J) hu 2
      nlinarith [Nat.floor_le (sq_nonneg (r J)),mul_le_mul_of_nonneg_left hx (sq_nonneg (J:ℝ))]
  exact H

theorem disk_symbol (ρ : Plane → ℝ) (hr : unitRadii r) (hJ : 2 ≤ J) :
    cutSymbol (diskProfile ρ r J) J = radiusMask ρ true (r J) := by
  funext k
  have hj : (J:ℝ) ≠ 0 := by exact_mod_cast (by omega : J ≠ 0)
  have hk : ∃ m : ℕ, freqLen k ^ 2 = (m:ℝ) := by
    refine ⟨k.1.natAbs^2 + k.2.natAbs^2,?_⟩
    simp only [freqLen_sq,Nat.cast_add,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs,sq_abs]
  obtain ⟨m,hm⟩ := hk
  rw [cutSymbol,diskProfile,if_pos hJ,sample_sq,← mul_assoc,← mul_pow,
    mul_inv_cancel₀ hj,one_pow,one_mul,hm,radiusMask,if_pos rfl]
  split
  · rename_i h
    apply Real.smoothTransition.one_of_one_le
    have he := Nat.le_floor (n:=m) (hm ▸ pow_le_pow_left₀ (freqLen_nonneg _) h 2 : (m:ℝ) ≤ (r J)^2)
    linarith [show (m:ℝ) ≤ (⌊(r J)^2⌋₊:ℝ) by exact_mod_cast he]
  · rename_i h
    apply Real.smoothTransition.zero_of_nonpos
    have he : ⌊(r J)^2⌋₊ < m := by
      rw [Nat.floor_lt (sq_nonneg _),← hm]
      exact pow_lt_pow_left₀ (lt_of_not_ge h) ((Nat.cast_nonneg J).trans (hr J).1) (by decide)
    have ha : (⌊(r J)^2⌋₊:ℝ) + 1 ≤ m := by exact_mod_cast he
    exact sub_nonpos.mpr ha

theorem fitted_variance (ρ : Plane → ℝ) (hr : unitRadii r) (hJ : 2 ≤ J) (D : ℝ) :
    smoothVariance (diskProfile ρ r J) D J = varianceAt ρ D true (r J) := by
  rw [smoothVariance,disk_symbol ρ hr hJ,varianceAt]
  have ht : (2*J:ℕ) ≤ ⌈2*r J⌉₊ := by
    have he : ((2*J:ℕ):ℝ) ≤ (⌈2*r J⌉₊:ℝ) := by
      apply le_trans _ (Nat.le_ceil _)
      push_cast
      exact mul_le_mul_of_nonneg_left (hr J).1 (by norm_num)
    exact_mod_cast he
  apply sum_subset (freqBox_mono ht)
  intro k _ hk
  have hn : ¬freqLen k ≤ r J := by
    intro h
    apply hk
    apply mem_freqBox.mpr
    apply inBox_of_freqLen
    have hj : (2:ℝ) ≤ J := by exact_mod_cast hJ
    push_cast
    linarith [(hr J).2]
  simp [radiusMask,hn]

theorem disk_grid (ρ : Plane → ℝ) (hr : unitRadii r) (hJ : 2 ≤ J)
    (D : ℝ) (q : ℕ) (f : Grid N → ℝ) :
    gridCutWick (diskProfile ρ r J) q J (smoothVariance (diskProfile ρ r J) D J) f =
      gridPowerAt ρ D q true (r J) f := by
  funext x
  rw [gridCutWick,gridCut,disk_symbol ρ hr hJ,fitted_variance ρ hr hJ]
  rfl

end Kawasaki.Chaos

