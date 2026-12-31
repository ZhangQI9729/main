import Kawasaki.ReceivedNoise

/-! The future white noise gives both the martingale and the exact
conditional cross moment, also on a nontrivial extension. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}
variable {a d ν A χ m₀ : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}
variable {D : Type} [mD : MeasurableSpace D] {Q : Measure D} [IsProbabilityMeasure Q]
    {π : D → W} {ξ : Isonormal Q SpaceTime} {s t T : ℝ}
variable {p q : Probe} {M L : ℝ → W → ℝ}
namespace ReceivedNoise
variable (h : ReceivedNoise P 𝓕 π ξ a d T p M)
include h

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem inc_meas (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Measurable (inc M s t) :=
  (h.meas ⟨hs.trans hst,ht⟩).sub (h.meas ⟨hs,hst.trans ht⟩)

theorem mart (hT : 0 ≤ T) : SquareMartingale P 𝓕 T M := by
  have hi (t : ℝ) (ht : t ∈ Icc 0 T) : Integrable (M t) P :=
    ((memLp_two_iff_integrable_sq (h.meas ht).aestronglyMeasurable).mpr
      (h.square ht)).integrable (by norm_num)
  refine ⟨h.zero,h.cont,martingale_window hT h.zero h.adapted hi ?_,fun _ ht => h.square ht⟩
  intro s t hs hst ht U hu
  have he := h.on_past (h.inc_meas hs hst ht) (Lp.stronglyMeasurable _).measurable
    (h.inc_eq hs hst ht) hs (Isonormal.future_meas (p.signal_after a d hs hst)) hu
  unfold inc at he
  rw [integral_sub (hi t ⟨hs.trans hst,ht⟩).integrableOn
    (hi s ⟨hs,hst.trans ht⟩).integrableOn,ξ.mean,mul_zero] at he
  exact (sub_eq_zero.mp he).symm

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem mixed (g : ReceivedNoise P 𝓕 π ξ a d T q L) (ha : 0 < a) (hd : 0 < d)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) {U : Set W} (hu : MeasurableSet[𝓕 s] U) :
    (∫ w in U, inc M s t w * inc L s t w ∂P) = P.real U * ((t-s)*p.energy q a d) := by
  let x := p.signal a d t - p.signal a d s
  let y := q.signal a d t - q.signal a d s
  have he : ∀ᵐ z ∂Q, inc M s t (π z) * inc L s t (π z) = ξ.action x z * ξ.action y z := by
    filter_upwards [h.inc_eq hs hst ht,g.inc_eq hs hst ht] with z h1 h2
    exact congrArg₂ (· * ·) h1 h2
  have hx : Measurable[ξ.future s] (ξ.action x) :=
    Isonormal.future_meas (p.signal_after a d hs hst)
  have hy : Measurable[ξ.future s] (ξ.action y) :=
    Isonormal.future_meas (q.signal_after a d hs hst)
  rw [h.on_past ((h.inc_meas hs hst ht).mul (g.inc_meas hs hst ht))
    ((Lp.stronglyMeasurable _).measurable.mul (Lp.stronglyMeasurable _).measurable)
    he hs (hx.mul hy) hu,ξ.covariance,Probe.signal_pair p q ha hd hs hst]

end ReceivedNoise
end Kawasaki
