import Kawasaki.MildDecay

/-! Convolution on continuous inputs for a compactly supported multiplier without any monotonicity restriction. -/
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
open Finset
variable {F : ℝ → Spectrum} {z : Spectrum} {f : ℝ → ℝ} {r T : ℝ}

variable {P g : Plane → ℝ} {c d γ : ℝ} {L : ℝ} {m : ℕ}
open scoped ComplexConjugate

structure BoxSymbol (P : Plane → ℝ) : Prop where
  box : ∀ x, P x ≠ 0 → ‖x‖ ≤ 2

namespace BoxSymbol
variable {J : ℝ} (h : BoxSymbol ρ)
include h

theorem cut_mem (hJ : 1 ≤ J) (k : Frequency) (hk : cutSymbol ρ J k ≠ 0) :
    k ∈ freqBox ⌈2*J⌉₊ := by
  have hh := diff_mem h.box hJ 0 0 k hk
  simpa only [enlargedBox,Nat.cast_zero,add_zero,mul_comm J 2] using hh

theorem kernel_eval (hJ : 1 ≤ J) :
    smoothKernel ρ J = ⇑(trigSum (freqBox ⌈2*J⌉₊) (fun k => cutSymbol ρ J k)) := by
  funext v
  rw [trigSum_eval]
  exact seriesT_eval (h.cut_mem hJ) _

theorem kernel_cont (hJ : 1 ≤ J) : Continuous (smoothKernel ρ J) := by
  rw [h.kernel_eval hJ]
  exact ContinuousMap.continuous _

theorem cut_covers (hJ : 1 ≤ J) (u : Spectrum) :
    covers (freqBox ⌈2*J⌉₊) (cutSpectrum ρ J u) := by
  intro k hk
  have hz := not_ne_iff.mp (mt (h.cut_mem hJ k) hk)
  simp [cutSpectrum,hz]

theorem convolution (hJ : 1 ≤ J) {f : Torus → ℂ} (hf : Integrable f haarTorus) (v : Torus) :
    lowPass ρ J (transform f) v = ∫ y, smoothKernel ρ J (v-y) * f y ∂haarTorus := by
  have hi (k : Frequency) : Integrable (fun y => f y * conj (charT k y)) haarTorus := by
    refine hf.mul_bdd (g := fun y => conj (charT k y)) (by fun_prop) (c := 1) ?_
    exact ae_of_all _ fun y => by simp
  have he (y : Torus) :
      smoothKernel ρ J (v-y) * f y =
      ∑ k ∈ freqBox ⌈2*J⌉₊, (cutSymbol ρ J k * charT k v) * (f y * conj (charT k y)) := by
    rw [h.kernel_eval hJ, trigSum_eval, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [charT_sub]; ring
  simp only [lowPass, trigSum_eval, he]
  rw [integral_finset_sum _ (fun i _ => (hi i).const_mul _)]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul,cutSpectrum,transform]; ring

theorem lowPass_norm (hJ : 1 ≤ J) (f : C(Torus,ℂ)) :
    ‖lowPass ρ J (fourierT f)‖ ≤ (∫ v, ‖smoothKernel ρ J v‖ ∂haarTorus) * ‖f‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro v
  have hi := ((h.kernel_cont hJ).comp (continuous_const (y := v) |>.sub continuous_id)).norm
    |>.integrable_of_hasCompactSupport (μ := haarTorus) (HasCompactSupport.of_compactSpace _)
  change ‖lowPass ρ J (transform f) v‖ ≤ _
  rw [h.convolution hJ (f.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  apply le_trans (norm_integral_le_of_norm_le (hi.mul_const ‖f‖) ?_)
  · rw [integral_mul_const]
    exact le_of_eq (congrArg (· * ‖f‖)
      (integral_sub_left_eq_self (fun u => ‖smoothKernel ρ J u‖) haarTorus v))
  exact ae_of_all _ fun y => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

end BoxSymbol

variable {J : ℝ}
theorem block_mult (hb : BoxSymbol P) (h : Cutoff ρ) (hJ : 1 ≤ J) (j : ℕ) (u : Spectrum) :
    block ρ j (cutSpectrum P J u) = lowPass P J (fourierT (block ρ j u)) := by
  rw [h.block_on (hb.cut_covers hJ u),lowPass]
  congr 1
  funext k
  rw [cutSpectrum,cutSpectrum,h.block_coeff]; ring


end Kawasaki.Comparison

