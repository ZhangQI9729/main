import Kawasaki.FutureNoise

/-! An adapted continuous version of a represented martingale.
Increments read only the vector field after the earlier time. -/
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

def Probe.signal (p : Probe) (a d t : ℝ) := sigmaStar a d • p.direction t.toNNReal

theorem Probe.signal_after (p : Probe) (a d : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    AfterTime s (p.signal a d t - p.signal a d s) := by
  rw [signal,signal,← smul_sub]
  filter_upwards [Lp.coeFn_smul (sigmaStar a d) (p.direction t.toNNReal - p.direction s.toNNReal),
    Lp.coeFn_sub (p.direction t.toNNReal) (p.direction s.toNNReal),
    (p.negGrad_lp t.toNNReal).coeFn_toLp,(p.negGrad_lp s.toNNReal).coeFn_toLp] with z h1 h2 h3 h4 hz
  rw [h1,Pi.smul_apply,h2,Pi.sub_apply,direction,direction,h3,h4]
  simp only [negGrad,timeIndicator,Set.indicator,mem_Icc,show s.toNNReal.val = s from Real.coe_toNNReal _ hs,
    show t.toNNReal.val = t from Real.coe_toNNReal _ (hs.trans hst),hz,hz.trans hst,and_true,sub_self,smul_zero]

theorem Probe.signal_pair (p q : Probe) (ha : 0 < a) (hd : 0 < d)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    inner ℝ (p.signal a d t - p.signal a d s) (q.signal a d t - q.signal a d s) =
      (t-s)*p.energy q a d := by
  simp only [signal,inner_sub_left,inner_sub_right,Probe.scaled_inner ha hd,
    show s.toNNReal.val = s from Real.coe_toNNReal _ hs,show t.toNNReal.val = t from Real.coe_toNNReal _ (hs.trans hst),min_self,
    min_eq_left hst,min_eq_right hst]
  ring

structure ReceivedNoise (P : Measure W) (𝓕 : Filtration ℝ m) (π : D → W)
    (ξ : Isonormal Q SpaceTime) (a d T : ℝ) (p : Probe) (M : ℝ → W → ℝ) : Prop
    extends FilteredNoise P 𝓕 π ξ where
  zero : M 0 = 0
  adapted : ∀ t ∈ Icc 0 T, Measurable[𝓕 t] (M t)
  cont : ∀ᵐ w ∂P, ContinuousOn (fun t => M t w) (Icc 0 T)
  eq : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂Q, M t (π z) = ξ.action (p.signal a d t) z

namespace ReceivedNoise
variable (h : ReceivedNoise P 𝓕 π ξ a d T p M)
include h

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem meas (ht : t ∈ Icc 0 T) : Measurable (M t) :=
  (h.adapted _ ht).mono (𝓕.le _) le_rfl

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem square (ht : t ∈ Icc 0 T) : Integrable (fun w => (M t w)^2) P := by
  have hi := (Lp.memLp (ξ.action (p.signal a d t))).integrable_sq
  apply (h.projection.integrable_comp ((h.meas ht).pow_const _).aestronglyMeasurable).mp
  exact hi.congr ((h.eq t ht).mono fun _ he => congrArg (fun x : ℝ => x^2) he.symm)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem inc_eq (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∀ᵐ z ∂Q, inc M s t (π z) = ξ.action (p.signal a d t - p.signal a d s) z := by
  rw [map_sub]
  filter_upwards [h.eq s ⟨hs,hst.trans ht⟩,h.eq t ⟨hs.trans hst,ht⟩,
    Lp.coeFn_sub (ξ.action (p.signal a d t)) (ξ.action (p.signal a d s))] with z h₁ h₂ he
  rw [inc,h₁,h₂,he,Pi.sub_apply]

end ReceivedNoise
end Kawasaki
