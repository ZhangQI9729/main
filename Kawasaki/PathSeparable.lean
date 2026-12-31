import Kawasaki.StepChart

/-! Separability of all càdlàg paths by density of a countable union of finite step charts. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T r s : ℝ} {E : Type} [MetricSpace E]

open TopologicalSpace

theorem dense_chart (hT : 0 ≤ T) :
    Dense (⋃ n, Set.range (chart T E n)) := by
  haveI : Nonempty (Window T) := ⟨⟨0,le_rfl,hT⟩⟩
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨n,u,hi,hu⟩ := finite_cells f (half_pos he)
  let F := f.val ∘ Function.invFun (cell u)
  refine ⟨chart T E n (⟨u,hi⟩,F),Set.mem_iUnion.mpr ⟨n,mem_range_self _⟩,?_⟩
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply dist_le_uniform (half_pos he).le
  intro t
  exact (hu t _ (Function.invFun_eq (f := cell u) ⟨t,rfl⟩).symm).le

theorem separable (T : ℝ) (E : Type) [MetricSpace E] [SecondCountableTopology E] :
    SeparableSpace (DPath T E) := by
  rcases le_or_gt 0 T with ht|ht
  · have hs := IsSeparable.iUnion fun n => isSeparable_range (chart_cont T E n)
    obtain ⟨S,hS,hc⟩ := hs.closure
    exact (separableSpace_iff _).mpr ⟨S,hS,fun x => hc (dense_chart ht x)⟩
  haveI : Subsingleton (DPath T E) := ⟨fun _ _ => DPath.ext fun t =>
    (ht.not_ge (t.property.1.trans t.property.2)).elim⟩
  infer_instance

end Kawasaki.DPath

