import Kawasaki.ComplexMultiplier

/-! One Euler step for the conditional characteristic function. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}

def waveRatio (u c r : ℝ) : ℂ := 1 - (u:ℂ)^2/2 * ((r*c:ℝ):ℂ)

theorem waveRatio_norm {u c r : ℝ} (hr : 0 ≤ r*c) (hu : u^2/2 * (r*c) ≤ 1) :
    ‖waveRatio u c r‖ ≤ 1 := by
  rw [show waveRatio u c r = ((1 - u^2/2 * (r*c):ℝ):ℂ) by simp [waveRatio],
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu)]
  exact sub_le_self _ (mul_nonneg (by positivity) hr)

namespace LinearBracket
variable (h : LinearBracket P 𝓕 T M M c) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {G : W → ℂ} (hg : Measurable[𝓕 s] G) (hb : ∀ w, ‖G w‖ ≤ 1) (u : ℝ)
include h hs hst ht hg hb

theorem taylor_mean :
    Integrable (fun w => G w * charTaylor u (inc M s t w)) P ∧
    (∫ w, G w * charTaylor u (inc M s t w) ∂P) = waveRatio u c (t-s) * (∫ w, G w ∂P) := by
  have hm := (hg.mono (𝓕.le s) le_rfl).aestronglyMeasurable (μ := P)
  have hi := Integrable.of_bound hm 1 (ae_of_all P hb)
  have h₁ := ((h.left.mart.inc_integrable hs hst ht).ofReal.bdd_mul hm
    (ae_of_all P hb)).const_mul ((u:ℂ)*Complex.I)
  have h₂ := ((h.left.inc_lp hs hst ht).integrable_sq.ofReal.bdd_mul hm
    (ae_of_all P hb)).const_mul ((u:ℂ)^2/2)
  have he (w) : G w * charTaylor u (inc M s t w) =
      G w + ((u:ℂ)*Complex.I)*(G w * (inc M s t w:ℂ)) -
        ((u:ℂ)^2/2)*(G w * ((inc M s t w ^ 2:ℝ):ℂ)) := by unfold charTaylor; ring
  simp_rw [he]
  refine ⟨(hi.add h₁).sub h₂,?_⟩
  erw [integral_sub (f := fun w => G w + ((u:ℂ)*Complex.I)*(G w * (inc M s t w:ℂ)))
    (hi.add h₁) h₂,integral_add hi h₁,integral_const_mul,integral_const_mul,
    h.left.mart.complex_zero hs hst ht hg hb,h.complex_square hs hst ht hg hb,waveRatio]
  ring

theorem wave_step :
    ‖(∫ w, G w * charWave (u*inc M s t w) ∂P) - waveRatio u c (t-s) * (∫ w, G w ∂P)‖ ≤
      ∫ w, 4*u^2*charWeight u (inc M s t w)*(inc M s t w)^2 ∂P := by
  obtain ⟨hi,he⟩ := h.taylor_mean hs hst ht hg hb u
  have hm := (h.left.mart.inc_meas hs hst ht).mono (𝓕.le t) le_rfl
  have hG : Integrable (fun w => G w * charWave (u*inc M s t w)) P :=
    Integrable.of_bound (((hg.mono (𝓕.le _) le_rfl).mul
      (charWave_cont.measurable.comp (measurable_const.mul hm))).aestronglyMeasurable)
      1 (ae_of_all _ fun w => by rw [norm_mul,norm_charWave,mul_one]; exact hb _)
  have hC : Measurable (fun w => 4*u^2*charWeight u (inc M s t w)) :=
    measurable_const.mul (measurable_const.min
      (continuous_abs.measurable.comp (measurable_const.mul hm)))
  have hB := (h.left.inc_lp hs hst ht).integrable_sq.bdd_mul hC.aestronglyMeasurable (c := 4*u^2)
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (charWeight_nonneg _ _))]
      exact mul_le_of_le_one_right (by positivity) (charWeight_le _ _))
  rw [← he,← integral_sub hG hi]
  refine norm_integral_le_integral_norm _ |>.trans (integral_mono (hG.sub hi).norm hB ?_)
  intro w
  simp only [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hb w)).trans (charWave_taylor _ _)

end LinearBracket
end Kawasaki
