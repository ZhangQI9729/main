import Kawasaki.JointLaws
import Kawasaki.NoiseLaw

/-! Stationarity on the measurable space of two-sided step paths.
The σ-field is induced by the coordinate evaluations. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    {p : S → ℝ} {hsym : J.Symmetric p} {hp : ∀ x, 0 ≤ p x} {h1 : ∑ x, p x = 1}
    {a s t : ℝ}

abbrev StepSample (S : Type) := {w : ℝ → S // StepPath w}

omit [Fintype S] in
theorem StepPath.add {v : ℝ → S} (h : StepPath v) (a : ℝ) :
    StepPath (fun t => v (a+t)) := by
  constructor
  · intro t
    obtain ⟨u,h₁,h₂⟩ := h.1 (a+t)
    exact ⟨u-a,by linarith,fun r h₃ h₄ => h₂ _ (by linarith) (by linarith)⟩
  intro t
  obtain ⟨u,h₁,z,h₂⟩ := h.2 (a+t)
  exact ⟨u-a,by linarith,z,fun r h₃ h₄ => h₂ _ (by linarith) (by linarith)⟩

variable [MeasurableSpace S] [MeasurableSingletonClass S]

theorem StepSample.joint (f : S → ℝ) :
    Measurable (fun z : StepSample S × ℝ => f (z.1.val z.2)) :=
  jointly_measurable (Y := fun t (w : StepSample S) => w.val t) f
    (fun t => (measurable_of_countable _).comp
      ((measurable_pi_apply t).comp measurable_subtype_coe))
    (fun w => w.property.1)

namespace Chain
variable (h : Chain ℓ μ X)

def shifted (t : ℝ) (w : Ω) : StepSample S :=
  ⟨fun s => X (t+s) w,(h.regular w).add t⟩

omit [MeasurableSingletonClass S] in
theorem shifted_meas (t : ℝ) : Measurable (h.shifted t) :=
  (measurable_pi_lambda _ fun s => h.measurable (t+s)).subtype_mk

variable [IsProbabilityMeasure μ] [Nonempty S]
    (g : Chain (stationary hsym hp h1) μ X)

omit [MeasurableSingletonClass S] in
theorem shifted_law (s t : ℝ) : μ.map (g.shifted s) = μ.map (g.shifted t) := by
  let v (r : ℝ) (w : Ω) := (g.shifted r w).val
  have hv (r : ℝ) : Measurable (v r) := (g.shifted_meas r).subtype_coe
  have he : μ.map (v s) = μ.map (v t) := by
    apply pi_law_ext
    intro D
    rw [Measure.map_map (Finset.measurable_restrict _) (hv s),
      Measure.map_map (Finset.measurable_restrict _) (hv t)]
    apply Measure.ext
    intro A hA
    have hm (r : ℝ) : Measurable (D.restrict ∘ v r) := (Finset.measurable_restrict D).comp (hv r)
    rw [Measure.map_apply (hm s) hA,Measure.map_apply (hm t) hA]
    have ha := (g.toRawChain.shift_raw s).observe (g.toRawChain.shift_raw t)
      (fun j : D => j.val) (A.indicator (fun _ => (1:ℝ)))
    change (∫ x, A.indicator (fun _ => (1:ℝ)) ((D.restrict ∘ v s) x) ∂μ) =
      ∫ x, A.indicator (fun _ => (1:ℝ)) ((D.restrict ∘ v t) x) ∂μ at ha
    simp only [← Set.indicator_comp_right] at ha
    change (∫ x, ((D.restrict ∘ v s) ⁻¹' A).indicator (1 : Ω → ℝ) x ∂μ) =
      ∫ x, ((D.restrict ∘ v t) ⁻¹' A).indicator (1 : Ω → ℝ) x ∂μ at ha
    rw [integral_indicator_one (hA.preimage (hm s)),
      integral_indicator_one (hA.preimage (hm t))] at ha
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ha
  apply Measure.ext
  rintro A ⟨D,hD,rfl⟩
  rw [Measure.map_apply (g.shifted_meas s) (measurable_subtype_coe hD),
    Measure.map_apply (g.shifted_meas t) (measurable_subtype_coe hD)]
  exact (Measure.map_apply (hv s) hD).symm.trans ((congrArg (fun q : Measure (ℝ → S) =>
    q D) he).trans (Measure.map_apply (hv t) hD))

end Chain
end Kawasaki.JumpSystem
