import Kawasaki.RadiusOperator
import Kawasaki.LittleGrid

/-! Only the dyadic blocks through the common support of the two multipliers enter the comparison. -/
open MeasureTheory Filter Finset Real
open scoped Topology NNReal ComplexConjugate
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {J R s D : ℝ} {N : ℕ}
namespace Cutoff
variable (h : Cutoff ρ)
include h

def lowBlocks (ρ : Plane → ℝ) (J : ℝ) (u : Spectrum) :=
  ∑ j ∈ range (boxLevel ⌈4*J⌉₊+1), block ρ j u

theorem radius_prefix (hr : R ≤ 2*J) (u : Spectrum) :
    lowPass ρ R u = lowPass ρ R (fourierT (lowBlocks ρ J u)) := by
  unfold lowPass
  ext v
  rw [trigSum_eval,trigSum_eval]
  refine sum_congr rfl fun k hk => ?_
  have hf : freqLen k ≤ (2:ℝ)^boxLevel ⌈4*J⌉₊ :=
    level_covers _ _ (freqBox_mono (Nat.ceil_mono (by linarith)) hk)
  have he : fourierT (lowBlocks ρ J u) k = u k := by
    conv_rhs => rw [← h.coeff_recover u _ hf]
    simp only [fourierT,lowBlocks,ContinuousMap.sum_apply,sum_mul]
    exact integral_finset_sum _ (fun j _ =>
      (show Continuous (fun x => block ρ j u x * conj (charT k x)) by fun_prop)
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [cutSpectrum,cutSpectrum,he]

theorem prefix_norm (hs : 0 < s) (hJ : 1 ≤ J) (x : Little h (-s)) :
    ‖lowBlocks ρ J (coeff h (-s) x)‖ ≤
      (4^s/(2^s-1)*11^s) * J^s * ‖x‖ := by
  have hj : 0 < J := by linarith
  have hh (j) : ‖block ρ j (coeff h (-s) x)‖ ≤ dyadicWeight s j * ‖x‖ := by
    simpa only [neg_neg] using block_le h (-s) j x
  unfold lowBlocks
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => hh j).trans ?_)
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (weight_sum hs _).trans
  rw [mul_assoc,← Real.mul_rpow (by positivity) hj.le,mesh,Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity),inv_inv]
  have hp := Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hs
  apply mul_le_mul_of_nonneg_left _ (by exact div_nonneg (by positivity) (by linarith))
  exact Real.rpow_le_rpow (by positivity)
    (by linarith [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 4*J)]) hs.le

end Cutoff

end Kawasaki

