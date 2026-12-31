import Kawasaki.TorusCharacters
import Kawasaki.DriftModes

/-! Real waves. Equality of discrete and continuum inner products
on non-aliased frequencies. -/
open MeasureTheory Finset Real
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki
variable {N : ℕ}

def torusWave (k : Frequency) (z : ℂ) (v : Torus) := (z * charT k v).re

theorem torusWave_cont (k : Frequency) (z : ℂ) : Continuous (torusWave k z) :=
  Complex.continuous_re.comp (continuous_const.mul (charT k).continuous)

theorem torusWave_prod (k l : Frequency) (z w : ℂ) (v : Torus) :
    torusWave k z v * torusWave l w v =
      (torusWave (k-l) (z*conj w) v + torusWave (k+l) (z*w) v)/2 := by
  simp only [torusWave,sub_eq_add_neg,charT_add,charT_neg,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem torusWave_mean (k : Frequency) (z : ℂ) :
    ∫ v, torusWave k z v ∂haarTorus = if k = 0 then z.re else 0 := by
  have he : (∫ v : Torus, charT k v ∂haarTorus) = if k = 0 then 1 else 0 := by
    simpa using charT_orthogonal k 0
  have hi : Integrable (fun v => z * charT k v) haarTorus := (continuous_const (y := z) |>.mul (charT k).continuous).integrable_of_hasCompactSupport
    (μ := haarTorus) (HasCompactSupport.of_compactSpace _)
  change ∫ v, RCLike.re (z * charT k v) ∂haarTorus = _
  rw [integral_re hi,integral_const_mul,he]
  split <;> simp

theorem gridWave_mean {k : Frequency} (hk : InBox N k) (z : ℂ) :
    mesh N ^ 2 * (∑ x : Grid N, torusWave k z (gridPoint x)) = if k = 0 then z.re else 0 := by
  have he : index N k = 0 ↔ k = 0 := by
    have hz : index N 0 = 0 := by simp [index]
    exact ⟨fun h => index_injective hk (by exact ⟨Nat.zero_le _,Nat.zero_le _⟩)
      (h.trans hz.symm), fun h => h ▸ hz⟩
  simp only [torusWave,charT_grid,← Complex.re_sum,← mul_sum,mode_sum,he]
  split
  · simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,
      sub_zero,mesh_card]
    have := mesh_pos N
    field_simp
  · simp

def wavePair (k l : Frequency) (z w : ℂ) :=
  ((if k-l = 0 then (z*conj w).re else 0) + (if k+l = 0 then (z*w).re else 0))/2

theorem torusWave_int (k l : Frequency) (z w : ℂ) :
    ∫ v, torusWave k z v * torusWave l w v ∂haarTorus = wavePair k l z w := by
  have hi (i : Frequency) (u : ℂ) : Integrable (torusWave i u) haarTorus :=
    (torusWave_cont i u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [torusWave_prod,integral_div,integral_add (hi _ _) (hi _ _),torusWave_mean,wavePair]

theorem gridWave_pair {k l : Frequency} (h1 : InBox N (k-l)) (h2 : InBox N (k+l))
    (z w : ℂ) :
    gridPair (mesh N) (wave (index N k) z) (wave (index N l) w) = wavePair k l z w := by
  change mesh N ^ 2 * ∑ x : Grid N, wave (index N k) z x * wave (index N l) w x = _
  have he (i : Frequency) (u : ℂ) (x : Grid N) :
      wave (index N i) u x = torusWave i u (gridPoint x) := by rw [wave,torusWave,charT_grid]
  simp only [he,torusWave_prod,← sum_div,sum_add_distrib,← mul_div_assoc,mul_add,
    gridWave_mean h1,gridWave_mean h2,wavePair]

end Kawasaki
