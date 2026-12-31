import Kawasaki.SampleLaw

/-! Uniqueness at the level of Borel laws on the Skorokhod space. -/
open MeasureTheory Filter Finset
open scoped ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω Λ : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ ℓ' : J.Schedule} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ : Measure Ω} {ν : Measure Λ} {X : ℝ → Ω → S} {Y : ℝ → Λ → S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] {T : ℝ}

omit [Nonempty S] [IsProbabilityMeasure μ] in
theorem StepSample.read_meas (ht : 0 ≤ T) (F : S → E) :
    Measurable (fun w : StepSample S => w.property.window T F) := by
  apply DPath.measurable_of_charts ht (stepSet_compact T F) (fun w => w.property.in_chart T F)
  intro t
  exact (measurable_of_countable F).comp ((measurable_pi_apply _).comp measurable_subtype_coe)

theorem Chain.future_law (h : Chain ℓ μ X) (g : Chain ℓ' ν Y) (hr : ℓ.Runs 0)
    (hr' : ℓ'.Runs 0) (he : μ.map (X 0) = ν.map (Y 0))
    (ht : 0 ≤ T) (F : S → E) : μ.map (h.window T F) = ν.map (g.window T F) := by
  classical
  have h₁ := h.future hr _ (ℓ.nonneg 0) (ℓ.total 0) rfl
  have h₂ := g.future hr' _ (ℓ.nonneg 0) (ℓ.total 0) (h.same_initial g he).symm
  have hl := congrArg (Measure.map (fun w : StepSample S => w.property.window T F))
    (h₁.sample_law h₂)
  rw [Measure.map_map (StepSample.read_meas ht F) h₁.sample_meas,
    Measure.map_map (StepSample.read_meas ht F) h₂.sample_meas] at hl
  have hw : h.window T F = h₁.window T F := by
    funext w
    exact DPath.ext fun t => by rw [window_eval,window_eval,forward_eq X t.property.1]
  have hw' : g.window T F = h₂.window T F := by
    funext w
    exact DPath.ext fun t => by rw [window_eval,window_eval,forward_eq Y t.property.1]
  rw [hw,hw']
  exact hl

end Kawasaki.JumpSystem

