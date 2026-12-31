import Kawasaki.WeightedSquare
import Kawasaki.InitialChange

/-! A possibly unbounded change of the time-zero law preserves the
martingale and bracket identities. Square integrability follows by
using the square root of the likelihood in the increment estimate. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {W S : Type} [m : MeasurableSpace W] [MeasurableSpace S]
    {P Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ}
    {X : W → S} {π₀ : ProbabilityMeasure S}


namespace InitialChange
variable (h : InitialChange Q P X π₀) (hm : Measurable[𝓕 0] X)
include h

omit [IsProbabilityMeasure Q] [IsProbabilityMeasure P] in
theorem integrable_iff {f : W → ℝ} : Integrable f P ↔
    Integrable (fun w => ((π₀ : Measure S).rnDeriv (Q.map X) (X w)).toReal * f w) Q := by
  rw [h.density]
  exact integrable_withDensity_iff_integrable_smul'
    ((Measure.measurable_rnDeriv _ _).comp h.meas)
    (ae_of_ae_map h.meas.aemeasurable (Measure.rnDeriv_lt_top _ _))

include hm

theorem square (hb : LinearBracket Q 𝓕 T M M c) (ht : t ∈ Icc 0 T) :
    Integrable (fun w => M t w ^ 2) P := by
  let R (w : W) := ((π₀ : Measure S).rnDeriv (Q.map X) (X w)).toReal
  have hr : Measurable[𝓕 0] R := ((Measure.measurable_rnDeriv _ _).comp hm).ennreal_toReal
  have hi : Integrable R Q := by
    have h₁ := h.integrable_iff.mp (integrable_const (1:ℝ))
    simpa only [mul_one] using h₁
  have hs : Integrable (fun w => (√(R w))^2) Q := by
    simpa only [R,Real.sq_sqrt ENNReal.toReal_nonneg] using hi
  have hw := (hb.weight_sq le_rfl ht.1 ht.2 hr.sqrt hs).1.integrable_sq
  apply h.integrable_iff.mpr
  simpa only [inc,hb.left.zero,Pi.zero_apply,sub_zero,mul_pow,R,
    Real.sq_sqrt ENNReal.toReal_nonneg] using hw

theorem onWindow (hT : 0 ≤ T) (hM : OnWindow Q 𝓕 T M) (h₀ : M 0 = 0)
    (hi : ∀ t ∈ Icc 0 T, Integrable (M t) P) :
    OnWindow P 𝓕 T M := by
  refine martingale_window hT h₀ (fun t ht => hM.adapted ht le_rfl) hi ?_
  intro s t hs hst ht A hA
  have hA' := 𝓕.le s _ hA
  have hu := hi s ⟨hs,hst.trans ht⟩
  have hv := hi t ⟨hs.trans hst,ht⟩
  let R (w : W) := ((π₀ : Measure S).rnDeriv (Q.map X) (X w)).toReal
  have hr : Measurable[𝓕 s] R :=
    ((Measure.measurable_rnDeriv _ _).comp (hm.mono (𝓕.mono hs) le_rfl)).ennreal_toReal
  have hw : Integrable (fun w => A.indicator R w * inc M s t w) Q := by
    simp_rw [← Set.indicator_mul_left]
    exact (h.integrable_iff.mp (show Integrable (inc M s t) P from hv.sub hu)).indicator hA'
  have hz := hM.weighted hs hst ht (hr.indicator hA) hw
  have he : (∫ w in A, inc M s t w ∂P) = 0 := by
    rw [← integral_indicator hA',h.integral]
    refine Eq.trans (integral_congr_ae ?_) hz
    filter_upwards with w
    exact (A.indicator_mul_right R (inc M s t)).symm.trans (A.indicator_mul_left _ _)
  unfold inc at he
  rw [integral_sub hv.integrableOn hu.integrableOn,sub_eq_zero] at he
  exact he.symm

end InitialChange
end Kawasaki

