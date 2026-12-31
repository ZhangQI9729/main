import Kawasaki.CellPaths
import Mathlib.Topology.MetricSpace.Polish

/-! Continuity of all finite step path charts in the topology of uniform time displacement. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T r s : ℝ} {E : Type} [MetricSpace E]

abbrev StepParameters (T : ℝ) (E : Type) (n : ℕ) :=
  {u : Fin n → Window T // Interior u} × (Set (Fin n) × Bool → E)

def chart (T : ℝ) (E : Type) [MetricSpace E] (n : ℕ) (x : StepParameters T E n) :=
  cellPath x.1.val x.2

theorem chart_cont (T : ℝ) (E : Type) [MetricSpace E] (n : ℕ) : Continuous (chart T E n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff'.mpr
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := x.1.property.perturb (half_pos he)
  have hm : Continuous (fun z : StepParameters T E n => marks z.1.val) :=
    continuous_pi fun i => continuous_subtype_val.comp
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
  have hg := ((moveCost_cont (marks x.1.val)).comp hm).tendsto x
  have hn : ∀ᶠ z in 𝓝 x, moveCost (marks x.1.val) (marks z.1.val) < δ :=
    hg.eventually (gt_mem_nhds (by simpa only [Function.comp_apply,moveCost_self] using hd))
  have hv : ∀ᶠ z in 𝓝 x, ∀ i, dist (z.2 i) (x.2 i) < ε/2 := by
    apply eventually_all.mpr
    intro i
    exact Metric.tendsto_nhds.mp
      (((continuous_apply i).comp continuous_snd).tendsto x) _ (half_pos he)
  filter_upwards [hn,hv] with z hz hg'
  obtain ⟨e,hc,hu⟩ := hδ _ hz
  rw [dist_comm]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply Aligned.j1
  refine ⟨e,hc,fun t => ?_⟩
  change dist (x.2 (cell x.1.val t)) (z.2 (cell z.1.val (e t))) ≤ _
  rw [cell_move hu,dist_comm]
  exact (hg' _).le

end Kawasaki.DPath

