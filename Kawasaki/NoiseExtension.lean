import Kawasaki.OrthogonalNoise

/-! Extension theorem for prescribed Gaussian random variables with
the Gram matrix of a (possibly redundant) family in a Hilbert space. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open ProbabilityTheory Submodule
namespace Isonormal
variable {D : Type} [MeasurableSpace D] {Q : Measure D} [IsProbabilityMeasure Q]

def generated (x : ι → E) := (span ℝ (range x)).topologicalClosure

def generator (x : ι → E) (i : ι) : generated x :=
  ⟨x i,le_topologicalClosure _ (subset_span (mem_range_self i))⟩

theorem generated_dense (x : ι → E) :
    (span ℝ (range (generator x))).topologicalClosure = ⊤ := by
  have he : (generated x).subtype '' (↑(span ℝ (range (generator x))) : Set (generated x)) =
      ↑(span ℝ (range x)) := by
    change ↑(map (generated x).subtype (span ℝ (range (generator x)))) = (↑(span ℝ (range x)) : Set E)
    rw [Submodule.map_span,← range_comp]
    rfl
  refine top_unique fun u _ => ?_
  change u ∈ closure (↑(span ℝ (range (generator x))) : Set (generated x))
  rw [closure_subtype,← coe_subtype,he]
  exact u.property

theorem extension [CompleteSpace E] {x : ι → E} {Y : ι → Lp ℝ 2 P}
    (h : ∀ i j, inner ℝ (x i) (x j) = inner ℝ (Y i) (Y j))
    (hg : ∀ (S : Finset ι) (c : ι → ℝ), NormalWave (∑ i ∈ S, c i • Y i)) :
    ∃ (s : Set E) (ξ : Isonormal (P.prod (NormalCoordinates.law s)) E),
      ∀ i, ξ.action (x i) = leftLift P _ (Y i) := by
  haveI : CompleteSpace (generated x) :=
    (span ℝ (range x)).isClosed_topologicalClosure.completeSpace_coe
  have he (i j : ι) :
      inner ℝ (generator x i) (generator x j) = inner ℝ (Y i) (Y j) := h i j
  obtain ⟨ξ,hξ⟩ := of_gram he (generated_dense x) hg
  obtain ⟨s,⟨ζ⟩⟩ := NormalCoordinates.exists_isonormal E
  refine ⟨s,ξ.extend ζ,fun i => ?_⟩
  rw [← hξ i]
  exact ξ.extend_eq ζ (generator x i)

end Isonormal
end Kawasaki
