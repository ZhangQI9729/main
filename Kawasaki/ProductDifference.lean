import Kawasaki.ClassicalProduct

/-! Bilinear difference identity and stability of the large-space product. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {k : Frequency} {ρ : Plane → ℝ} {s t C A B D E : ℝ} {u v w z : Spectrum}

theorem BesovBound.mono (hu : BesovBound ρ s u A) (ha : A ≤ B) :
    BesovBound ρ s u B := fun j => (hu j).trans ha

theorem BesovBound.add (hu : BesovBound ρ s u A) (hv : BesovBound ρ s v B) :
    BesovBound ρ s (u+v) (A+B) := by
  intro j
  rw [blockSize,block_add]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_pos _ _).le).trans
  rw [mul_add]
  exact add_le_add (hu j) (hv j)

theorem productCoeff_sub_left (h : Summable (fun p => fourierT (blockProduct ρ u w p) k))
    (h' : Summable (fun p => fourierT (blockProduct ρ v w p) k)) :
    productCoeff ρ (u-v) w k = productCoeff ρ u w k - productCoeff ρ v w k := by
  rw [productCoeff,productCoeff,productCoeff,← h.tsum_sub h']
  exact tsum_congr fun p => by simp only [blockProduct,block_sub,sub_mul,fourierT_sub]

theorem productCoeff_sub_right (h : Summable (fun p => fourierT (blockProduct ρ u w p) k))
    (h' : Summable (fun p => fourierT (blockProduct ρ u z p) k)) :
    productCoeff ρ u (w-z) k = productCoeff ρ u w k - productCoeff ρ u z k := by
  rw [productCoeff,productCoeff,productCoeff,← h.tsum_sub h']
  exact tsum_congr fun p => by simp only [blockProduct,block_sub,mul_sub,fourierT_sub]

namespace ProductRule
variable (r : ProductRule s t C) (h : Cutoff ρ)
include r h

theorem difference (hu : BesovBound ρ s u A) (hv : BesovBound ρ s v B)
    (hw : BesovBound ρ t w D) (hz : BesovBound ρ t z E) :
    productCoeff ρ u w - productCoeff ρ v z =
      productCoeff ρ (u-v) w + productCoeff ρ v (w-z) := by
  funext k
  have hwv := r.coeff_series h hv hw k
  rw [Pi.sub_apply,Pi.add_apply,productCoeff_sub_left (r.coeff_series h hu hw k) hwv,
    productCoeff_sub_right hwv (r.coeff_series h hv hz k)]
  abel

theorem stability {δ ε : ℝ} (hu : BesovBound ρ s u A) (hv : BesovBound ρ s v B)
    (hw : BesovBound ρ t w D) (hz : BesovBound ρ t z E)
    (huv : BesovBound ρ s (u-v) δ) (hwz : BesovBound ρ t (w-z) ε) :
    BesovBound ρ t (productCoeff ρ u w - productCoeff ρ v z)
      (2*h.smoothC*C*(δ*D+B*ε)) := by
  rw [r.difference h hu hv hw hz]
  apply ((r.torus h huv hw).add (r.torus h hv hwz)).mono
  exact le_of_eq (by ring)

end ProductRule
end Kawasaki
