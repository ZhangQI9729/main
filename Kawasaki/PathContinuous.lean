import Kawasaki.PathMetric
import Mathlib.Topology.ContinuousMap.Compact

/-! The continuous paths form a closed subspace. On convergence
to this subspace the J₁ topology gives uniform convergence. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T : ℝ} {E : Type} [MetricSpace E]

def ofContinuous (f : C(Window T,E)) : DPath T E :=
  ⟨f,fun _ => f.continuous.continuousWithinAt,
    fun t => ⟨f t,f.continuous.continuousWithinAt⟩,(isCompact_range f.continuous).isBounded⟩

@[simp] theorem ofContinuous_val (f : C(Window T,E)) (t) : ofContinuous f t = f t := rfl

theorem continuous_ofContinuous : Continuous (ofContinuous (T := T) (E := E)) := by
  refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε,hε,fun y hy => ?_⟩
  exact lt_of_le_of_lt (dist_le_uniform dist_nonneg fun t => ContinuousMap.dist_apply_le_dist t) hy

theorem closed_continuous : IsClosed {f : DPath T E | Continuous f.val} := by
  apply isClosed_of_closure_subset
  intro f hf
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hd : 0 < ε/3 := by linarith
  obtain ⟨g,hg,hu⟩ := Metric.mem_closure_iff.mp hf _ hd
  obtain ⟨e,he⟩ := match_lt (f := f) (g := g) hu
  have hc : Continuous (fun r => g (e r)) := Continuous.comp hg e.continuous
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := t)) _ hd
  refine ⟨δ,hδ,fun r hr => ?_⟩
  have h1 : dist (g (e r)) (g (e t)) < ε/3 := h hr
  have h2 := (he t).2
  rw [dist_comm] at h2
  linarith [dist_triangle (f r) (g (e r)) (f t),dist_triangle (g (e r)) (g (e t)) (f t),(he r).2]

theorem j1_uniform {f : DPath T E} (hf : Continuous f.val) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : DPath T E, dist g f < δ → ∀ t, dist (g t) (f t) < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) _ (half_pos hε)
  refine ⟨min δ (ε/2),lt_min hδ (half_pos hε),fun g hg t => ?_⟩
  obtain ⟨e,he⟩ := match_lt (f := g) (g := f) hg
  have h1 := h (lt_min_iff.mp (he t).1).1
  rw [dist_comm] at h1
  exact (dist_triangle _ (f (e t)) _).trans_lt
    ((add_lt_add (lt_min_iff.mp (he t).2).2 h1).trans_eq (add_halves ε))

theorem eval_continuousAt {f : DPath T E} (hf : Continuous f.val) (t : Window T) :
    ContinuousAt (fun g : DPath T E => g t) f := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := j1_uniform hf hε
  exact ⟨δ,hδ,fun g hg => h g hg t⟩

theorem tendsto_iff_uniform {ι : Type*} {l : Filter ι} {g : ι → DPath T E} {f : DPath T E}
    (hf : Continuous f.val) : Tendsto g l (𝓝 f) ↔ TendstoUniformly (fun i => (g i).val) f.val l := by
  rw [Metric.tendsto_nhds,Metric.tendstoUniformly_iff]
  constructor
  · intro hg ε hε
    obtain ⟨δ,hδ,h⟩ := j1_uniform hf hε
    filter_upwards [hg _ hδ] with i hi t
    exact (dist_comm _ _).trans_lt (h _ hi t)
  intro hg ε hε
  filter_upwards [hg _ (half_pos hε)] with i hi
  rw [dist_comm]
  exact lt_of_le_of_lt (dist_le_uniform (half_pos hε).le fun t => (hi t).le) (half_lt_self hε)

end Kawasaki.DPath
