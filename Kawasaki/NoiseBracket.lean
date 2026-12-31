import Kawasaki.NoiseMoments

/-! Conditional covariances of increments imply the compensated
product martingale of e:br. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}

theorem SquareMartingale.past_product (h : SquareMartingale P 𝓕 T M)
    (g : SquareMartingale P 𝓕 T L) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {A : Set W} (ha : MeasurableSet[𝓕 s] A) :
    (∫ w in A, M s w * inc L s t w ∂P) = 0 := by
  have hm := (h.mart.adapted ⟨hs,hst.trans ht⟩ le_rfl).indicator ha
  have hi := (h.lp ⟨hs,hst.trans ht⟩).indicator (𝓕.le s A ha)
  have he := g.orthogonal hs hst ht hm hi
  simp_rw [← Set.indicator_mul_left A (M s) (inc L s t),integral_indicator (𝓕.le s _ ha)] at he
  exact he

theorem LinearBracket.of_mixed (hT : 0 ≤ T) (h : SquareMartingale P 𝓕 T M)
    (g : SquareMartingale P 𝓕 T L)
    (hm : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ A, MeasurableSet[𝓕 s] A →
      (∫ w in A, inc M s t w * inc L s t w ∂P) = P.real A * ((t-s)*c)) :
    LinearBracket P 𝓕 T M L c := by
  have hi (r : ℝ) (hr : r ∈ Icc 0 T) : Integrable (corrected M L c r) P :=
    ((h.lp hr).integrable_mul (g.lp hr)).sub (integrable_const _)
  refine ⟨h,g,martingale_window hT ?_ ?_ hi ?_⟩
  · ext; simp [corrected,h.zero]
  · intro r hr
    exact ((h.mart.adapted hr le_rfl).mul (g.mart.adapted hr le_rfl)).sub measurable_const
  intro s t hs hst ht A ha
  have hs' : s ∈ Icc 0 T := ⟨hs,hst.trans ht⟩
  have h0 : Integrable (fun w => M s w * inc L s t w) P :=
    (h.lp hs').integrable_mul (g.inc_lp hs hst ht)
  have h1 : Integrable (fun w => L s w * inc M s t w) P :=
    (g.lp hs').integrable_mul (h.inc_lp hs hst ht)
  have h2 : Integrable (fun w => inc M s t w * inc L s t w) P :=
    (h.inc_lp hs hst ht).integrable_mul (g.inc_lp hs hst ht)
  have he : corrected M L c t = fun w => corrected M L c s w +
      (M s w * inc L s t w + (L s w * inc M s t w +
        (inc M s t w * inc L s t w - (t-s)*c))) := by
    ext; unfold corrected inc; ring
  have hr : Integrable (fun w => inc M s t w * inc L s t w - (t-s)*c) P :=
    h2.sub (integrable_const _)
  have hu : Integrable (fun w => L s w * inc M s t w +
      (inc M s t w * inc L s t w - (t-s)*c)) P := h1.add hr
  have hv : Integrable (fun w => M s w * inc L s t w + (L s w * inc M s t w +
      (inc M s t w * inc L s t w - (t-s)*c))) P := h0.add hu
  rw [he,integral_add (hi s hs').integrableOn hv.integrableOn,
    integral_add h0.integrableOn hu.integrableOn,integral_add h1.integrableOn hr.integrableOn,
    integral_sub h2.integrableOn (integrable_const _),h.past_product g hs hst ht ha,
    g.past_product h hs hst ht ha,hm s t hs hst ht A ha,setIntegral_const,smul_eq_mul]
  ring

theorem ReceivedNoise.bracket {D : Type} [MeasurableSpace D] {Q : Measure D}
    [IsProbabilityMeasure Q] {π : D → W} {ξ : Isonormal Q SpaceTime} {p q : Probe} {d : ℝ}
    (h : ReceivedNoise P 𝓕 π ξ a d T p M) (g : ReceivedNoise P 𝓕 π ξ a d T q L)
    (ha : 0 < a) (hd : 0 < d) (hT : 0 ≤ T) :
    LinearBracket P 𝓕 T M L (p.energy q a d) :=
  LinearBracket.of_mixed hT (h.mart hT) (g.mart hT)
    (fun _ _ hs hst ht _ hu => h.mixed g ha hd hs hst ht hu)

end Kawasaki
