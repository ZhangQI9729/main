import Kawasaki.FutureChain

/-! Uniqueness on the two-sided measurable space of step paths. -/
open MeasureTheory Filter Finset
open scoped ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω Λ : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ ℓ' : J.Schedule} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} {X : ℝ → Ω → S} {Y : ℝ → Λ → S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Nonempty S] [MeasurableSpace S]
namespace Chain

def sample (h : Chain ℓ μ X) (w : Ω) : StepSample S := ⟨fun t => X t w,h.regular w⟩

omit [Nonempty S] [IsProbabilityMeasure μ] in
theorem sample_meas (h : Chain ℓ μ X) : Measurable h.sample :=
  (measurable_pi_lambda _ h.measurable).subtype_mk

theorem sample_law (h : Chain ℓ μ X) (g : Chain ℓ ν Y) : μ.map h.sample = ν.map g.sample := by
  let v (w : Ω) := (h.sample w).val
  let u (w : Λ) := (g.sample w).val
  have hv : Measurable v := h.sample_meas.subtype_coe
  have hu : Measurable u := g.sample_meas.subtype_coe
  have he : μ.map v = ν.map u := by
    apply pi_law_ext
    intro D
    rw [Measure.map_map (Finset.measurable_restrict _) hv,
      Measure.map_map (Finset.measurable_restrict _) hu]
    apply Measure.ext
    intro A hA
    have hm := (Finset.measurable_restrict D).comp hv
    have hm' := (Finset.measurable_restrict D).comp hu
    rw [Measure.map_apply hm hA,Measure.map_apply hm' hA]
    have ha := h.toRawChain.observe g.toRawChain (fun j : D => j.val) (A.indicator (fun _ => (1:ℝ)))
    change (∫ x, A.indicator (fun _ => (1:ℝ)) ((D.restrict ∘ v) x) ∂μ) =
      ∫ x, A.indicator (fun _ => (1:ℝ)) ((D.restrict ∘ u) x) ∂ν at ha
    simp only [← Set.indicator_comp_right] at ha
    change (∫ x, ((D.restrict ∘ v) ⁻¹' A).indicator (1 : Ω → ℝ) x ∂μ) =
      ∫ x, ((D.restrict ∘ u) ⁻¹' A).indicator (1 : Λ → ℝ) x ∂ν at ha
    rw [integral_indicator_one (hA.preimage hm),integral_indicator_one (hA.preimage hm')] at ha
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ha
  apply Measure.ext
  rintro A ⟨D,hD,rfl⟩
  rw [Measure.map_apply h.sample_meas (measurable_subtype_coe hD),
    Measure.map_apply g.sample_meas (measurable_subtype_coe hD)]
  exact (Measure.map_apply hv hD).symm.trans ((congrArg (fun q : Measure (ℝ → S) =>
    q D) he).trans (Measure.map_apply hu hD))

end Chain

end Kawasaki.JumpSystem

