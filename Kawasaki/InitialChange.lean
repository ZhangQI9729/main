import Kawasaki.PathRecovery
import Kawasaki.EquilibriumLimits

/-! §8 e:entropy. Change the initial distribution of the actual
chain by its initial density on the original probability space. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω]
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Y : Ω → S} {π : ProbabilityMeasure S}

structure InitialChange (μ ν : Measure Ω) (Y : Ω → S) (π : ProbabilityMeasure S) : Prop where
  meas : Measurable Y
  init : ν.map Y = π
  density : ν = μ.withDensity ((π : Measure S).rnDeriv (μ.map Y) ∘ Y)
  entropy : klDiv ν μ = klDiv (π : Measure S) (μ.map Y)

omit [IsProbabilityMeasure ν] in
theorem initial_change (hy : Measurable Y) (h : (π : Measure S) ≪ μ.map Y) :
    ∃ ν : Measure Ω, IsProbabilityMeasure ν ∧ InitialChange μ ν Y π := by
  obtain ⟨p,he,hd,hk⟩ := lift_law ⟨μ,inferInstance⟩ Y hy π h
  exact ⟨p,p.prop,hy,congrArg ProbabilityMeasure.toMeasure he,hd,hk⟩

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem InitialChange.rn (h : InitialChange μ ν Y π) [IsProbabilityMeasure μ] :
    ν.rnDeriv μ =ᵐ[μ] (π : Measure S).rnDeriv (μ.map Y) ∘ Y := by
  rw [h.density]
  exact Measure.rnDeriv_withDensity _ ((Measure.measurable_rnDeriv _ _).comp h.meas)

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem InitialChange.ac (h : InitialChange μ ν Y π) : ν ≪ μ := by
  rw [h.density]; exact withDensity_absolutelyContinuous _ _

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem InitialChange.integral (h : InitialChange μ ν Y π) (f : Ω → ℝ) :
    (∫ w, f w ∂ν) = ∫ w, ((π : Measure S).rnDeriv (μ.map Y) (Y w)).toReal * f w ∂μ := by
  rw [h.density,integral_withDensity_eq_integral_toReal_smul
    ((Measure.measurable_rnDeriv _ _).comp h.meas)
    (ae_of_ae_map h.meas.aemeasurable (Measure.rnDeriv_lt_top _ _))]
  rfl

namespace JumpSystem

def forwardPath (X : ℝ → Ω → S) (t : ℝ) := X (max 0 t)

omit [MeasurableSpace S] [MeasurableSpace Ω] in
theorem forward_eq (X : ℝ → Ω → S) {t : ℝ} (ht : 0 ≤ t) : forwardPath X t = X t :=
  congrArg X (max_eq_right ht)

omit [MeasurableSpace S] in
theorem StepPath.forward {x : ℝ → S} (h : StepPath x) :
    StepPath (fun t => x (max 0 t)) := by
  constructor
  · intro t
    obtain ⟨u,hu,he⟩ := h.1 (max 0 t)
    exact ⟨u,(le_max_right _ _).trans_lt hu,fun r htr hru =>
      he _ (max_le_max le_rfl htr) (max_lt ((le_max_left _ _).trans_lt hu) hru)⟩
  intro t
  rcases le_or_gt t 0 with ht | ht
  · exact ⟨t-1,by linarith,x 0,fun r _ hrt => congrArg x (max_eq_left (hrt.le.trans ht))⟩
  obtain ⟨v,hv,z,he⟩ := h.2 t
  exact ⟨v,hv,z,fun r hvr hrt => he _ (hvr.trans_le (le_max_right _ _)) (max_lt ht hrt)⟩

end JumpSystem
end Kawasaki
