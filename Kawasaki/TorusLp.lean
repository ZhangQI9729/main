import Kawasaki.KernelOperator
import Kawasaki.SmoothBounds

/-! The uniform Lᵖ estimate on the unit torus, stated in integral form
for finite p and with an almost everywhere majorant at infinity. -/
open MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Kawasaki.Cutoff
variable {ρ : Plane → ℝ} (h : Cutoff ρ) {p J L : ℝ} {f : Torus → ℂ}
include h

theorem kernel_row (hJ : 1 ≤ J) (v : Torus) :
    (∫ y, ‖smoothKernel ρ J (v-y)‖ ∂haarTorus) ≤ h.smoothC := by
  rw [integral_sub_left_eq_self (fun u => ‖smoothKernel ρ J u‖)]
  exact (Classical.choose_spec h.kernel_L1).2 J hJ

theorem kernel_col (hJ : 1 ≤ J) (y : Torus) :
    (∫ v, ‖smoothKernel ρ J (v-y)‖ ∂haarTorus) ≤ h.smoothC := by
  rw [integral_sub_right_eq_self (fun u => ‖smoothKernel ρ J u‖)]
  exact (Classical.choose_spec h.kernel_L1).2 J hJ

theorem torus_Lp (hJ : 1 ≤ J) (hp : 1 ≤ p) (hf : MemLp f (ENNReal.ofReal p) haarTorus) :
    (∫ v, ‖lowPass ρ J (transform f) v‖^p ∂haarTorus) ≤
      h.smoothC^p * ∫ v, ‖f v‖^p ∂haarTorus := by
  have hj : 0 < J := by linarith
  have hi := hf.integrable (ENNReal.one_le_ofReal.mpr hp)
  have hp' : 0 < p := by linarith
  have hfp := hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp'.le] at hfp
  let k : C(Torus,ℂ) := ⟨_,h.kernel_cont hj⟩
  simp only [h.convolution hj hi]
  exact kernel_operator h.smoothC_pos hp (K := fun v y => smoothKernel ρ J (v-y))
    ((h.kernel_cont hj).comp (continuous_fst.sub continuous_snd)).measurable
    (fun v y => k.norm_coe_le_norm (v-y)) (h.kernel_row hJ) (h.kernel_col hJ) hi hfp

theorem torus_Linfty (hJ : 1 ≤ J) (hf : Integrable f haarTorus)
    (hL : 0 ≤ L) (hb : ∀ᵐ v ∂haarTorus, ‖f v‖ ≤ L) :
    ‖lowPass ρ J (transform f)‖ ≤ h.smoothC * L := by
  apply (ContinuousMap.norm_le _ (mul_nonneg h.smoothC_pos.le hL)).mpr
  intro v
  have hj : 0 < J := by linarith
  rw [h.convolution hj hf]
  exact kernel_sup (((h.kernel_cont hj).comp (continuous_const.sub continuous_id))
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (h.kernel_row hJ v) hL hb

end Kawasaki.Cutoff
