import Kawasaki.EnergyAllCubes

/-! The L¹ renormalized coordinate determined by the trajectory. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {x y z : Phase} {w u : Noise T} {b c : ℝ → Phase} {L : ℝ}


def renormalized (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M χ : ℝ) (φ : ℕ → ℕ) (i : RealMode)
    (X : Trajectory T) : Lp ℝ 1 (timeLaw T) :=
  if χ = 0 then 0 else limUnder atTop (fun n => packedCube ht ρ D M (φ n) i X)

namespace Chart
variable (G : Chart H M D ν A χ T) (N : Net)

def nonlinearity (i : RealMode) (x : Phase) (w : Noise T) :=
  renormalized G.ht ρ D M χ G.φ i (G.flow N x w)

theorem renorm_limit (hw : N.Works G w) (hc : 0 < χ) (i : RealMode) (x : Phase) :
    Tendsto (G.cubes N i x w) atTop (𝓝 (G.nonlinearity N i x w)) := by
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete (G.all_cubes N hw hc i x)
  rw [nonlinearity,renormalized,if_neg hc.ne']
  change Tendsto _ _ (𝓝 (limUnder atTop (G.cubes N i x w)))
  rwa [hf.limUnder_eq]

theorem renorm_valid (hw : N.Works G w) (hx : G.validKey x w) (hc : 0 < χ) (i : RealMode) :
    G.nonlinearity N i x w = ((G.ready hx).mode_int i).toL1 _ :=
  tendsto_nhds_unique (G.renorm_limit N hw hc i x) (G.valid_limit N hw hx hc i)

theorem renorm_cont (hw : N.Works G w) (i : RealMode) :
    Continuous (fun x => G.nonlinearity N i x w) := by
  rcases G.hc.eq_or_lt with h|hc
  · simp only [nonlinearity,renormalized,if_pos h.symm]
    exact continuous_const
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [G.nearby N hw hc i x (half_pos hε)] with y hy
  rw [dist_comm]
  exact lt_of_le_of_lt (le_of_tendsto
    ((G.renorm_limit N hw hc i x).dist (G.renorm_limit N hw hc i y))
    (hy.mono fun _ hn => hn.le)) (half_lt_self hε)

end Chart

end Kawasaki.Energy

