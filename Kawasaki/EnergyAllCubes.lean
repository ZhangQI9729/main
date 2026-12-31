import Kawasaki.EnergyReadyCube

/-! Cauchy convergence in time of the Wick cubes for all initial data. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {x y z : Phase} {w u : Noise T} {b c : ℝ → Phase} {L : ℝ}
namespace Chart
variable (G : Chart H M D ν A χ T) (N : Net)

def cubes (i : RealMode) (x : Phase) (w : Noise T) (n : ℕ) :=
  packedCube G.ht ρ D M (G.φ n) i (G.flow N x w)

theorem valid_limit (hw : N.Works G w) (hx : G.validKey x w) (hc : 0 < χ) (i : RealMode) :
    Tendsto (G.cubes N i x w) atTop (𝓝 (((G.ready hx).mode_int i).toL1 _)) := by
  apply (G.ready hx).cube_limit G.seq hc
  rw [G.flow_eq N hw hx]
  exact fun _ => rfl

theorem nearby (hw : N.Works G w) (hc : 0 < χ) (i : RealMode) (x : Phase)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ n in atTop, dist (G.cubes N i x w n) (G.cubes N i y w n) < ε := by
  let L := ‖x‖^2 + ‖N.pt 0‖^2 + 1
  have hx : ‖x‖^2 < L := by unfold L; linarith [sq_nonneg ‖N.pt 0‖]
  have hz : ‖N.pt 0‖^2 < L := by unfold L; linarith [sq_nonneg ‖x‖]
  obtain ⟨K,hK⟩ := (G.eventual_good (hw 0)).exists
  obtain ⟨ω,hω,h₀,hb⟩ := G.cubic_uniform N hw hK hz hc i
  have hd : Tendsto (fun y => ω (dist x y)) (𝓝 x) (𝓝 0) := by
    simpa only [dist_self,h₀] using (show Tendsto (fun y => ω (dist x y)) (𝓝 x) (𝓝 (ω (dist x x))) from
      (hω.comp (continuous_const.dist continuous_id)).tendsto x)
  filter_upwards [hd.eventually_lt_const hε,
    ((continuous_id.tendsto x).norm.pow 2).eventually_lt_const hx] with y hy hy'
  filter_upwards [hb] with n hn
  rw [cubes,cubes,packedCube,packedCube,packed_dist]
  exact (hn _ _ hx hy').trans_lt hy

theorem all_cubes (hw : N.Works G w) (hc : 0 < χ) (i : RealMode) (x : Phase) :
    CauchySeq (G.cubes N i x w) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hδ : 0 < ε/3 := by positivity
  obtain ⟨j,hj⟩ := ((N.close x).eventually (G.nearby N hw hc i x hδ)).exists
  obtain ⟨m,hm⟩ := eventually_atTop.mp hj
  obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp
    (G.valid_limit N hw (hw (N.idx j x)) hc i).cauchySeq (ε/3) hδ
  let F := G.cubes N i x w
  let V := G.cubes N i (N.approx j x) w
  refine ⟨max m n,fun a ha b hb => ?_⟩
  have hd : dist (V a) (V b) < ε/3 := hn _ (by omega) _ (by omega)
  have hu : dist (F a) (V a) < ε/3 := hm a (by omega)
  have hv : dist (V b) (F b) < ε/3 := (dist_comm _ _).trans_lt (hm b (by omega))
  exact (dist_triangle4 (F a) (V a) (V b) (F b)).trans_lt (by linarith)

end Chart

end Kawasaki.Energy

