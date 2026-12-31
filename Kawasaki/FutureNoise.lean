import Kawasaki.ConservativeNoise

/-! Future white noise relative to a filtration pulled back to an
extension. Its whole future sigma algebra is independent of the past. -/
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

def AfterTime (s : ℝ) (x : SpaceTime) :=
  ∀ᵐ z ∂spaceTimeMeasure, z.1 ≤ s → x z = 0

def Isonormal.future (ξ : Isonormal Q SpaceTime) (s : ℝ) :=
  ⨆ x : {x : SpaceTime // AfterTime s x},
    MeasurableSpace.comap (ξ.action x.val) (inferInstance : MeasurableSpace ℝ)

omit [IsProbabilityMeasure Q] in
theorem Isonormal.future_meas {x : SpaceTime} (hx : AfterTime s x) :
    Measurable[ξ.future s] (ξ.action x) :=
  Measurable.of_comap_le (le_iSup (f := fun x : {x : SpaceTime // AfterTime s x} =>
    MeasurableSpace.comap (ξ.action x.val) _) ⟨x,hx⟩)

structure FilteredNoise (P : Measure W) (𝓕 : Filtration ℝ m) (π : D → W)
    (ξ : Isonormal Q SpaceTime) : Prop where
  projection : MeasurePreserving π Q P
  independent : ∀ s, 0 ≤ s → Indep (MeasurableSpace.comap π (𝓕 s)) (ξ.future s) Q

namespace FilteredNoise
variable (h : FilteredNoise P 𝓕 π ξ)
include h

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem on_past {f : W → ℝ} {g : D → ℝ} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ᵐ z ∂Q, f (π z) = g z) (hs : 0 ≤ s) (hm : Measurable[ξ.future s] g)
    {U : Set W} (hu : MeasurableSet[𝓕 s] U) :
    (∫ w in U, f w ∂P) = P.real U * ∫ z, g z ∂Q := by
  let A := π ⁻¹' U
  let F := A.indicator (fun _ => (1:ℝ))
  have ha : MeasurableSet[MeasurableSpace.comap π (𝓕 s)] A :=
    MeasurableSpace.measurableSet_comap.mpr ⟨U,hu,rfl⟩
  have hu' := 𝓕.le _ _ hu
  have ha' : MeasurableSet A := h.projection.measurable hu'
  have hF : Measurable[MeasurableSpace.comap π (𝓕 s)] F := measurable_const.indicator ha
  have hi : IndepFun F g Q := indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (h.independent s hs) hF.comap_le) hm.comap_le
  have hk := hi.integral_fun_mul_eq_mul_integral
    (measurable_const.indicator ha').aestronglyMeasurable hg.aestronglyMeasurable
  unfold F at hk
  simp_rw [← Set.indicator_mul_left A (fun _ => (1:ℝ)) g,one_mul,integral_indicator ha',
    setIntegral_const,smul_eq_mul,mul_one] at hk
  rw [← h.projection.map_eq,Measure.restrict_map h.projection.measurable hu',
    integral_map h.projection.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_congr_ae (ae_restrict_of_ae he),hk,Measure.real,Measure.real,
    Measure.map_apply h.projection.measurable hu']

end FilteredNoise
end Kawasaki
