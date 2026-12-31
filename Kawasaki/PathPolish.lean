import Kawasaki.PathUniform

/-! Polishness in the original J₁ topology. Completeness uses the equivalent controlled metric only. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T r s : ℝ} {E : Type} [MetricSpace E]

variable [CompleteSpace E]

theorem aligned_limit (x : ℕ → DPath T E)
    (hx : ∀ n, strongDist (x n) (x (n+1)) < decrement n) :
    ∃ y : DPath T E, ∀ n, strongDist (x n) y ≤ radius n := by
  choose e he hf using fun n => aligned_of_lt (hx n)
  obtain ⟨g,hg⟩ := clock_converges he
  obtain ⟨z,hz⟩ := uniform_path (x := fun n => retime (x n) (clock e n)) (field_diff hf)
  refine ⟨retime z g.symm,fun n => Aligned.bound ⟨_,hg n,fun t => ?_⟩⟩
  change dist (x n t) (z (g.symm (g ((clock e n).symm t)))) ≤ radius n
  rw [g.symm_apply_apply]
  have hh := hz n ((clock e n).symm t)
  change dist (x n (clock e n ((clock e n).symm t))) _ ≤ _ at hh
  rwa [OrderIso.apply_symm_apply] at hh

theorem controlled_complete (T : ℝ) (E : Type) [MetricSpace E] [CompleteSpace E] :
    @CompleteSpace (DPath T E) (controlledMetric T E).toPseudoMetricSpace.toUniformSpace := by
  letI : MetricSpace (DPath T E) := controlledMetric T E
  apply Metric.complete_of_convergent_controlled_sequences decrement decrement_pos
  intro x hx
  obtain ⟨y,hy⟩ := aligned_limit x (fun n => hx n n (n+1) le_rfl n.le_succ)
  refine ⟨y,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  filter_upwards [radius_zero.eventually (gt_mem_nhds he)] with n hn
  exact (hy n).trans_lt hn

theorem polish (T : ℝ) (E : Type) [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E] :
    PolishSpace (DPath T E) := by
  haveI := separable T E
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace (DPath T E) :=
    ⟨⟨controlledMetric T E,controlled_topology T E,controlled_complete T E⟩⟩
  exact PolishSpace.mk

end Kawasaki.DPath

