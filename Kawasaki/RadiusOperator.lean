import Kawasaki.RadiusDecay
import Kawasaki.SmoothBounds

/-! The difference of the two cutoff operators on continuous functions. -/
open MeasureTheory Filter Finset Real
open scoped Topology NNReal ComplexConjugate
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {J R s D : ℝ} {N : ℕ}
namespace Cutoff
variable (h : Cutoff ρ)
include h

theorem radius_operator :
    ∃ C : ℝ, 0 < C ∧ ∀ J R : ℝ, 1 ≤ J → J ≤ R → R ≤ J+1 → ∀ f : C(Torus,ℂ),
      ‖lowPass ρ R (fourierT f) - lowPass ρ J (fourierT f)‖ ≤ C/√J * ‖f‖ := by
  obtain ⟨C,hC,he⟩ := h.radius_L1
  refine ⟨C,hC,fun J R hJ hr ht f => ?_⟩
  have hj : 0 < J := by linarith
  have hR := hj.trans_le hr
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro v
  have hi (S : ℝ) (hS : 0 < S) :
      Integrable (fun y => smoothKernel ρ S (v-y)*f y) haarTorus :=
    (((h.kernel_cont hS).comp (continuous_const (y := v) |>.sub continuous_id)).mul f.continuous)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw := (((h.kernel_cont hR).sub (h.kernel_cont hj)).comp
    (continuous_const (y := v) |>.sub continuous_id)).norm
      |>.integrable_of_hasCompactSupport (μ := haarTorus) (HasCompactSupport.of_compactSpace _)
  have hf := f.continuous.integrable_of_hasCompactSupport (μ := haarTorus)
    (HasCompactSupport.of_compactSpace _)
  change ‖lowPass ρ R (transform f) v - lowPass ρ J (transform f) v‖ ≤ _
  rw [h.convolution hR hf,h.convolution hj hf,← integral_sub (hi _ hR) (hi _ hj)]
  apply (norm_integral_le_of_norm_le (hw.mul_const ‖f‖) ?_).trans
  · rw [integral_mul_const]
    have ha := integral_sub_left_eq_self
      (fun y => ‖smoothKernel ρ R y - smoothKernel ρ J y‖) haarTorus v
    exact mul_le_mul_of_nonneg_right (ha.le.trans (he J R hJ hr ht)) (norm_nonneg _)
  exact ae_of_all _ fun y => by
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

end Cutoff

end Kawasaki

