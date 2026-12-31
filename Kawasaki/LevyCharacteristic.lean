import Kawasaki.WaveIteration

/-! Lévy characterization, characteristic-function step. For any
past-measurable test the increment transform factors exactly. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
open Finset JumpSystem

theorem waveRatio_limit (u c a b : ℝ) :
    Tendsto (fun n : ℕ => waveRatio u c (gap a b n)^(n+1)) atTop
      (𝓝 (Complex.exp (-(((b-a)*c:ℝ):ℂ) * (u:ℂ)^2 / 2))) := by
  refine ((Complex.tendsto_one_add_div_pow_exp _).comp (tendsto_add_atTop_nat 1)).congr ?_
  intro n
  simp only [Function.comp_apply,waveRatio,gap,Nat.cast_add,Nat.cast_one,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  congr 1
  ring

namespace LinearBracket
variable (h : LinearBracket P 𝓕 T M M c) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
include h ha hab hb

theorem waveCost_tendsto (u : ℝ) :
    Tendsto (fun n => ∑ i ∈ Finset.range (n+1), ∫ w, waveCost M u a b n i w ∂P)
      atTop (𝓝 0) := by
  have hl := (h.meshWeight_tendsto u ha hab hb).const_mul (4*u^2)
  rw [mul_zero] at hl
  have hn (n i) (w : W) : 0 ≤ waveCost M u a b n i w :=
    mul_nonneg (mul_nonneg (by positivity) (charWeight_nonneg _ _)) (sq_nonneg _)
  refine squeeze_zero (fun n => sum_nonneg fun i _ => integral_nonneg (hn n i)) (fun n => ?_) hl
  have hh (i) := h.waveCost_integrable ha hab hb u n i
  have hm : Measurable (meshWeight M u a b n) := by
    apply Finset.measurable_sup'
    intro i hi
    obtain ⟨hl,hm,hr⟩ := node_bounds hab hi
    have hd := (h.left.mart.inc_meas (ha.trans hl) hm (hr.trans hb)).mono (𝓕.le _) le_rfl
    exact measurable_const.min (continuous_abs.measurable.comp (measurable_const.mul hd))
  have hi := (h.squareSum_integrable ha hab hb n).bdd_mul
    (continuous_abs.measurable.comp hm).aestronglyMeasurable (c := 1)
    (ae_of_all P fun w => by rw [Real.norm_eq_abs,Function.comp_apply,abs_abs]; exact meshWeight_le _ _ _ _ _ _)
  rw [← integral_finset_sum _ hh,← integral_const_mul]
  apply integral_mono (integrable_finset_sum _ hh) (hi.const_mul _)
  intro w
  simp only [squareSum,mul_sum,← mul_assoc]
  refine sum_le_sum fun i hi => ?_
  unfold waveCost
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (le_abs_self _)
  rw [meshWeight,Finset.sup'_apply]
  exact le_sup' (fun i => charWeight u (meshInc M a b n i w)) hi

theorem characteristic {G : W → ℂ} (hg : Measurable[𝓕 a] G) (hG : ∀ w, ‖G w‖ ≤ 1) (u : ℝ) :
    (∫ w, G w * charWave (u*inc M a b w) ∂P) =
      Complex.exp (-(((b-a)*c:ℝ):ℂ) * (u:ℂ)^2 / 2) * (∫ w, G w ∂P) := by
  let F := ∫ w, G w * charWave (u*inc M a b w) ∂P
  have hr := (waveRatio_limit u c a b).mul_const (∫ w, G w ∂P)
  have hz : ∀ᶠ n in atTop, ‖waveRatio u c (gap a b n)‖ ≤ 1 := by
    have ht := ((gap_limit a b).mul_const c).const_mul (u^2/2)
    rw [zero_mul,mul_zero] at ht
    filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with n hn
    apply waveRatio_norm _ hn
    obtain ⟨hl,hm,hr'⟩ := node_bounds hab (show 0 ∈ Finset.range (n+1) by simp)
    rw [← node_sub a b n 0,← h.variance (ha.trans hl) hm (hr'.trans hb)]
    exact integral_nonneg fun _ => sq_nonneg _
  have hl := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := F)).sub hr).norm
    (h.waveCost_tendsto ha hab hb u) (hz.mono fun n hn => h.wave_iterate ha hab hb hg hG u n hn)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hl)

end LinearBracket
end Kawasaki
