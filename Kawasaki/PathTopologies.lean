import Kawasaki.PathCells

/-! The controlled metric induces the J₁ topology used in the convergence theorem. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T r s : ℝ} {E : Type} [MetricSpace E]

theorem transfer_match (f : DPath T E) {ε : ℝ} (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ g, dist g f < δ → strongDist g f < ε := by
  have ha := half_pos he
  have hb := half_pos ha
  obtain ⟨n,u,hi,hc⟩ := finite_cells f hb
  obtain ⟨d,hd,hs⟩ := hi.perturb ha
  let δ := min (ε/2/2) (d/(n+1))
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hp,fun g hg => ?_⟩
  obtain ⟨e,hg'⟩ := match_lt (show jDist f g < δ from (dist_comm f g).trans_lt hg)
  have hm : moveCost (marks u) (marks (e ∘ u)) < d := by
    have hk : moveCost (marks u) (marks (e ∘ u)) ≤ n*δ := by
      simpa only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
        Finset.sum_le_card_nsmul Finset.univ (fun i => |marks (e ∘ u) i-marks u i|) δ
          (fun i _ => (dist_comm (e (u i)) (u i)).trans_le (hg' (u i)).1.le)
    have hl : δ * (n+1) ≤ d := (le_div_iff₀ (by positivity : (0:ℝ) < n+1)).mp (min_le_right _ _)
    linarith
  obtain ⟨e',he',hu⟩ := hs _ hm
  suffices Aligned f g (ε/2) from this.symm.bound.trans_lt (half_lt_self he)
  refine ⟨e',he',fun t => ?_⟩
  let z := e.symm (e' t)
  have hz : e z = e' t := e.apply_symm_apply _
  have heq : cell u t = cell u z := by
    rw [← cell_move hu t,← cell_move (e := e) (v := e ∘ u) (fun _ => rfl) z,hz]
  have hl := (hg' z).2.trans_le (show δ ≤ ε/2/2 from min_le_left _ _)
  rw [hz] at hl
  exact (dist_triangle _ (f z) _).trans (by linarith [hc t z heq])

theorem controlled_topology (T : ℝ) (E : Type) [MetricSpace E] :
    (controlledMetric T E).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (DPath T E)) := by
  refine le_antisymm (continuous_id_iff_le.mp ?_) (continuous_id_iff_le.mp ?_)
  · apply (@Metric.continuous_iff _ _ (controlledMetric T E).toPseudoMetricSpace
      (inferInstance : PseudoMetricSpace (DPath T E)) id).mpr
    exact fun f ε he => ⟨ε,he,fun g hg => (dist_le_strongDist g f).trans_lt hg⟩
  apply (@Metric.continuous_iff _ _ (inferInstance : PseudoMetricSpace (DPath T E))
    (controlledMetric T E).toPseudoMetricSpace id).mpr
  exact fun f _ => transfer_match f

end Kawasaki.DPath

