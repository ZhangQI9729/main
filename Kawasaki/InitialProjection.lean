import Kawasaki.InitialChange
import Kawasaki.ProductDensity

/-! A measurable path projection retaining the initial state preserves the entire entropy. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω S E : Type} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace E]
    {μ η : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    {X : Ω → S} {π : ProbabilityMeasure S}

theorem InitialChange.project (h : InitialChange μ η X π)
    {F : Ω → E} {Y : E → S} (hf : Measurable F) (hy : Measurable Y) (he : Y ∘ F = X) :
    InitialChange (μ.map F) (η.map F) Y π := by
  have hq : (μ.map F).map Y = μ.map X := by rw [Measure.map_map hy hf,he]
  have hp : (η.map F).map Y = π.toMeasure := by rw [Measure.map_map hy hf,he,h.init]
  refine ⟨hy,hp,?_,?_⟩
  · rw [hq,h.density,← Quadratic.map_density μ hf ((Measure.measurable_rnDeriv _ _).comp hy),
      Function.comp_assoc,he]
  · haveI := Measure.isProbabilityMeasure_map (μ := μ) hf.aemeasurable
    haveI := Measure.isProbabilityMeasure_map (μ := η) hf.aemeasurable
    rw [hq,← h.entropy]
    refine (entropy_map_le hf).antisymm ?_
    have hle := entropy_map_le (P := η.map F) (Q := μ.map F) hy
    rwa [hp,hq,← h.entropy] at hle

end Kawasaki

