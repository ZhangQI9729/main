import Kawasaki.EnergyOutlay

/-! Uniform control of all projected energies for arbitrary initial points. -/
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

def price (K L : ℝ) := multiplier H * exp (pairCost G.C ν χ K L)

theorem price_pos (K L : ℝ) : 0 < G.price K L := mul_pos (multiplier_pos H) (exp_pos _)

theorem trace_spends (hg : w ∈ G.good z K) (hx : G.validKey x w) (hy : G.validKey y w)
    (hl : ‖x‖^2 ≤ L) (hl' : ‖y‖^2 ≤ L) :
    Spends G.ht ρ ν χ (G.traceAt x w - G.traceAt y w) (G.price K L * ‖x-y‖^2) := by
  have he := (G.anchor hg).stability (G.plain hg.1 hx hl) (G.plain hg.1 hy hl')
  rw [G.initial hx,G.initial hy,sub_zero,action_zero,add_zero] at he
  have hu (j : ℕ) : outlay G.ht ρ ν χ j (G.traceAt x w-G.traceAt y w) =
      spent ν χ T j (G.raw x w) (G.raw y w) := by
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    rw [← fee_loc]
    rw [loc_sub]
    rfl
  intro J hJ
  rw [price,mul_assoc]
  apply (div_le_iff₀' (multiplier_pos H)).mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,hn,hb⟩ := ((G.seq.tendsto_atTop.eventually
    (eventually_ge_atTop (2*J))).and (he.paid ε hε)).exists
  exact ((div_le_iff₀' (multiplier_pos H)).mpr
    (outlay_nested G.ht H G.hn G.hc hJ hn _)).trans ((hu _).trans_le hb)

theorem flow_spends (hw : N.Works G w) (hg : w ∈ G.good z K)
    (hl : ‖x‖^2 < L) (hl' : ‖y‖^2 < L) :
    Spends G.ht ρ ν χ (G.flow N x w - G.flow N y w) (G.price K L * ‖x-y‖^2) := by
  intro J hJ
  have hx := G.flow_limit N hw x
  have hy := G.flow_limit N hw y
  apply le_of_tendsto_of_tendsto (((outlay_cont G.ht ρ ν χ J).tendsto _).comp (hx.sub hy))
    ((((N.close x).sub (N.close y)).norm.pow 2).const_mul (G.price K L))
  filter_upwards [((N.close x).norm.pow 2).eventually_lt_const hl,
    ((N.close y).norm.pow 2).eventually_lt_const hl'] with n hn hn'
  exact G.trace_spends hg (hw (N.idx n x)) (hw (N.idx n y)) hn.le hn'.le J hJ

end Chart

end Kawasaki.Energy

