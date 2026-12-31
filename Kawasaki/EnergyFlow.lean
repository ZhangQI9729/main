import Kawasaki.EnergyUniform

/-! The extension is continuous in the initial state for every common good noise. -/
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

theorem flow_lip (h : N.Works G w) (hg : w ∈ G.good z K) (hx : ‖x‖^2 < L)
    (hy : ‖y‖^2 < L) :
    dist (G.flow N x w) (G.flow N y w) ≤ G.factor K L * dist x y := by
  apply le_of_tendsto_of_tendsto ((G.flow_limit N h x).dist (G.flow_limit N h y))
    (((N.close x).dist (N.close y)).const_mul _)
  filter_upwards [((N.close x).norm.pow 2).eventually_lt_const hx,
    ((N.close y).norm.pow 2).eventually_lt_const hy] with n hn hm
  exact G.trace_lip hg (h _) (h _) hn.le hm.le

theorem flow_cont (h : N.Works G w) : Continuous fun x => G.flow N x w := by
  obtain ⟨K,hK⟩ := (G.eventual_good (h 0)).exists
  rw [continuous_iff_continuousAt]
  intro x
  let L := ‖x‖^2 + 1
  have hl : ‖x‖^2 < L := by unfold L; linarith
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have he : Tendsto (fun y => dist y x) (𝓝 x) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp tendsto_id
  have hd := he.const_mul (G.factor K L)
  rw [mul_zero] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [((tendsto_id (α := Phase) (x := 𝓝 x)).norm.pow 2).eventually_lt_const hl] with y hy
  exact G.flow_lip N h hK hy hl

theorem flow_first (h : N.Works G w) (x : Phase) :
    G.flow N x w ⟨0,le_rfl,G.ht⟩ = x := by
  have he := ((continuous_eval_const (⟨0,le_rfl,G.ht⟩ : Window T)).tendsto
    (G.flow N x w)).comp (G.flow_limit N h x)
  have ha (n : ℕ) : G.traceAt (N.approx n x) w ⟨0,le_rfl,G.ht⟩ = N.approx n x := by
    rw [trace_eq]; exact G.initial (h (N.idx n x))
  simp only [Function.comp_def,ha] at he
  exact tendsto_nhds_unique he (N.close x)

def last (x : Phase) (w : Noise T) := G.flow N x w ⟨T,G.ht,le_rfl⟩

theorem last_meas : Measurable (Function.uncurry (G.last N)) :=
  (continuous_eval_const _).measurable.comp (G.flow_meas N)

theorem last_cont (h : N.Works G w) : Continuous fun x => G.last N x w :=
  (continuous_eval_const _).comp (G.flow_cont N h)

end Chart
end Kawasaki.Energy

