import Kawasaki.RowHigh

/-! Polarization of the terminal spectral variance for two different row multipliers. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {B D r a : ℝ} {u v : Grid N → ℝ}
open scoped ComplexConjugate
variable {q J : ℝ} {ρ : Plane → ℝ} {ψ φ : Frequency → ℝ} {x y : Grid N}
    {U V : Grid N → Grid N → ℝ}

def MultRow (U : Grid N → Grid N → ℝ) (ψ : Frequency → ℝ) : Prop :=
  EvenSymbol ψ ∧ ∀ x z, symbol (U x) z = ψ (centered z) * mode z x

theorem point_mult (N : ℕ) : MultRow (pointRow (N := N)) 1 := by
  exact ⟨fun _ => rfl,fun x z => by
    simp [symbol,pointRow,apply_ite Complex.ofReal]⟩

theorem cut_mult (N : ℕ) (H : Cutoff ρ) (J : ℝ) :
    MultRow (cutRow (N := N) ρ J) (cutSymbol ρ J) :=
  ⟨H.cut_neg J,symbol_cutRow H J⟩

theorem row_intensity (u v : Grid N → ℝ) (z : Grid N) :
    Chaos.intensity (u+v) z = Chaos.intensity u z + Chaos.intensity v z +
      2*(symbol u z * conj (symbol v z)).re := by
  have he : symbol (u+v) z = symbol u z + symbol v z := by
    simp only [symbol,Pi.add_apply,Complex.ofReal_add,add_mul,sum_add_distrib]
  simp only [Chaos.intensity,he,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem cross_symbol (hU : MultRow U ψ) (hV : MultRow V φ)
    (K : Kac (Grid N)) (Q θ : ℝ) (x y : Grid N) :
    covariance K Q θ (U x + V y) =
      covariance K Q θ (U x) + covariance K Q θ (V y) +
      2*(symbol (Chaos.spectrum N (K.auxVariance Q θ) ψ φ) (x-y)).re := by
  rw [covariance,covariance,covariance,Chaos.symbol,sum_index,Complex.re_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [row_intensity,hU.2,hV.2,Chaos.spectrum,mode_symm (x-y),mode_sub,
    centered_index (mem_freqBox.mp hi),map_mul,Complex.conj_ofReal]
  simp only [Complex.ofReal_mul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im]
  ring

theorem cross_cov (hU : MultRow U ψ) (hV : MultRow V φ)
    (K : Kac (Grid N)) (Q θ : ℝ) (x y : Grid N) :
    covariance K Q θ (U x + V y) =
      covariance K Q θ (U x) + covariance K Q θ (V y) +
      2 * cov (weights N (K.auxVariance Q θ)) (Chaos.basis N ψ x) (Chaos.basis N φ y) := by
  rw [cross_symbol hU hV,
    ← basis_link hU.1 hV.1 (variance_even K Q θ) (by simp [Kac.auxVariance]) N x y,
    Complex.ofReal_re]

end Kawasaki.Auxiliary

