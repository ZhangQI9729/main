import Kawasaki.EnergyDense

/-! Locally uniform extension in the continuous-path norm. -/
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

def factor (K L : ℝ) := √(exp (pairCost G.C ν χ K L))

theorem trace_lip (hg : w ∈ G.good z K) (hx : G.validKey x w) (hy : G.validKey y w)
    (hl : ‖x‖^2 ≤ L) (hl' : ‖y‖^2 ≤ L) :
    dist (G.traceAt x w) (G.traceAt y w) ≤ G.factor K L * dist x y := by
  apply (ContinuousMap.dist_le (by unfold factor; positivity)).mpr
  intro t
  have he := (G.anchor hg).prefix_bound (G.plain hg.1 hx hl) (G.plain hg.1 hy hl') t.property
  rw [G.initial hx,G.initial hy,sub_zero,action_zero,add_zero] at he
  rw [trace_eq,trace_eq,dist_eq_norm,dist_eq_norm,factor]
  simpa only [Real.sqrt_mul (exp_pos _).le,Real.sqrt_sq (norm_nonneg _)]
    using Real.sqrt_le_sqrt he

def flow (x : Phase) (w : Noise T) :=
  limUnder atTop (fun n => G.traceAt (N.approx n x) w)

theorem flow_meas : Measurable (Function.uncurry (G.flow N)) :=
  (StronglyMeasurable.limUnder (l := atTop)
    (f := fun n (p : Phase × Noise T) => G.traceAt (N.approx n p.1) p.2)
    (fun n => (G.trace_meas.comp (((N.approx_meas n).comp measurable_fst).prodMk
      measurable_snd)).stronglyMeasurable)).measurable

theorem flow_limit (h : N.Works G w) (x : Phase) :
    Tendsto (fun n => G.traceAt (N.approx n x) w) atTop (𝓝 (G.flow N x w)) := by
  obtain ⟨K,hK⟩ := (G.eventual_good (h 0)).exists
  let L := ‖x‖^2 + 1
  have he : ∀ᶠ n in atTop, ‖N.approx n x‖^2 < L :=
    ((N.close x).norm.pow 2).eventually_lt_const (by unfold L; linarith)
  have hu : CauchySeq (fun n => G.traceAt (N.approx n x) w) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have hd := (cauchySeq_iff_tendsto_dist_atTop_0.mp (N.close x).cauchySeq).const_mul
      (G.factor K L)
    rw [mul_zero] at hd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    obtain ⟨n,hn⟩ := eventually_atTop.mp he
    filter_upwards [eventually_ge_atTop (n,n)] with m hm
    exact G.trace_lip hK (h _) (h _) (hn _ hm.1).le (hn _ hm.2).le
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hu
  unfold flow
  rwa [hp.limUnder_eq]

theorem flow_eq (h : N.Works G w) (hx : G.validKey x w) :
    G.flow N x w = G.traceAt x w := by
  obtain ⟨K,hK⟩ := (G.eventual_good hx).exists
  let L := ‖x‖^2 + 1
  have hl : ‖x‖^2 < L := by unfold L; linarith
  apply Tendsto.limUnder_eq
  rw [tendsto_iff_dist_tendsto_zero]
  have hd := (tendsto_iff_dist_tendsto_zero.mp (N.close x)).const_mul (G.factor K L)
  rw [mul_zero] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [((N.close x).norm.pow 2).eventually_lt_const hl] with n hn
  exact G.trace_lip hK (h _) hx hn.le hl.le

end Chart
end Kawasaki.Energy

