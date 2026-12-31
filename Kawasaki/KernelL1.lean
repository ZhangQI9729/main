import Kawasaki.ShiftedGridSum
import Kawasaki.LittleIdentification
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! §2, l:blockkernel. Integrate the translated grid bound. The torus
multiplier is exactly convolution with the kernel, on integrable inputs. -/
open MeasureTheory Filter Finset Real
open scoped Topology ComplexConjugate
noncomputable section
namespace Kawasaki

instance : Measure.IsAddHaarMeasure haarTorus := by unfold haarTorus; infer_instance
instance : Measure.IsAddRightInvariant haarTorus := by unfold haarTorus; infer_instance

instance : Measure.IsNegInvariant haarTorus :=
  Measure.IsAddHaarMeasure.isNegInvariant_of_regular haarTorus

def lowPass (ρ : Plane → ℝ) (J : ℝ) (u : Spectrum) :=
  trigSum (freqBox ⌈2*J⌉₊) (cutSpectrum ρ J u)

def transform (f : Torus → ℂ) : Spectrum := fun k =>
  ∫ v, f v * conj (charT k v) ∂haarTorus

namespace Cutoff
variable {ρ : Plane → ℝ} {J : ℝ} (h : Cutoff ρ)
include h

theorem cut_covers (hJ : 0 < J) (u : Spectrum) :
    covers (freqBox ⌈2*J⌉₊) (cutSpectrum ρ J u) := by
  intro k hk
  have hz := not_ne_iff.mp (mt (h.cut_mem hJ k) hk)
  simp [cutSpectrum,hz]

theorem kernel_L1 :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℝ, 1 ≤ J → (∫ v, ‖smoothKernel ρ J v‖ ∂haarTorus) ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.shifted_sum (θ := 0) le_rfl
  simp only [Real.rpow_zero, mul_one, div_one] at hb
  refine ⟨C,hC,?_⟩
  intro J hJ
  obtain ⟨N,hN⟩ := ((mesh_tendsto.const_mul J).eventually
    (gt_mem_nhds (by simp : J * 0 < (1:ℝ)))).exists
  have hi (y : Grid N) : Integrable (fun v => ‖smoothKernel ρ J (v-gridPoint y)‖) haarTorus :=
    ((h.kernel_cont (by linarith : 0 < J)).comp (continuous_id.sub continuous_const)).norm
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht := integral_mono ((integrable_finset_sum _ (fun i _ => hi i)).const_mul (mesh N ^ 2))
    (integrable_const C) (hb J hJ N (le_of_lt hN))
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => hi i)] at ht
  simp only [integral_sub_right_eq_self (fun v => ‖smoothKernel ρ J v‖), sum_const, card_univ,
    nsmul_eq_mul, mesh_card, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (mesh_pos N).ne'),
    one_mul,integral_const,probReal_univ,one_smul] at ht
  exact ht

theorem convolution (hJ : 0 < J) {f : Torus → ℂ} (hf : Integrable f haarTorus) (v : Torus) :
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

theorem lowPass_norm (hJ : 0 < J) (f : C(Torus,ℂ)) :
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

theorem block_cut (hJ : 0 < J) (j : ℕ) (u : Spectrum) :
    block ρ j (cutSpectrum ρ J u) = lowPass ρ J (fourierT (block ρ j u)) := by
  rw [h.block_on (h.cut_covers hJ u),lowPass]
  congr 1
  funext k
  rw [cutSpectrum,cutSpectrum,h.block_coeff]; ring

end Cutoff
end Kawasaki
