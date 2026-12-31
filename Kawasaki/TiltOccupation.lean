import Kawasaki.SpinOccupation
import Kawasaki.FutureWindow

/-! Equality of the error probabilities and field laws for an arbitrary realization of the new chain. -/
open MeasureTheory InformationTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω Λ : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ ℓ' : J.Schedule} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ η : Measure Ω} {ν : Measure Λ} {X : ℝ → Ω → S} {Y : ℝ → Λ → S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {π : ProbabilityMeasure S} {T : ℝ}

namespace Chain
variable (h : Chain ℓ μ X) (g : Chain ℓ' ν Y)
    (hr : ℓ.Runs 0) (hr' : ℓ'.Runs 0) (hc : InitialChange μ η (X 0) π)
    (he : ν.map (Y 0) = π.toMeasure) (ht : 0 ≤ T)
include h g hr hr' hc he ht
omit [IsProbabilityMeasure μ] in
theorem tilt_peak (f : S → ℝ) (δ : ℝ) :
    η.real {w | δ < peak (occupation X f 0) 0 T w} =
      ν.real {w | δ < peak (occupation Y f 0) 0 T w} := by
  rw [h.future_peak ht,g.future_peak ht,h.futureSample_tilt g hr hr' hc he]

omit [IsProbabilityMeasure μ] in
theorem tilt_bracket (f k : S → ℝ) (c δ : ℝ) :
    η.real (discrepancy T δ (J.compensator X f k 0) (fun t _ => t*c)) =
      ν.real (discrepancy T δ (J.compensator Y f k 0) (fun t _ => t*c)) := by
  rw [h.bracket_error ht,g.bracket_error ht]
  exact h.tilt_peak g hr hr' hc he ht _ _

omit [IsProbabilityMeasure μ] in
theorem tilt_window {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] (F : S → E) :
    η.map (h.window T F) = ν.map (g.window T F) := by
  obtain ⟨l,hl,hz⟩ := h.change_initial hr hc
  have hi : η.map (forwardPath X 0) = ν.map (Y 0) := by rw [forward_eq X le_rfl,hc.init,he]
  have hpath : h.window T F = hz.window T F := by
    funext w
    exact DPath.ext fun t => by rw [window_eval,window_eval,forward_eq X t.property.1]
  rw [hpath,hz.future_law g hl hr' hi ht]
end Chain

end Kawasaki.JumpSystem

