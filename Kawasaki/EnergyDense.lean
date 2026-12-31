import Kawasaki.EnergyGood

/-! A countable dense set of starts with a common exceptional set of noises. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {x y z : Phase} {w u : Noise T} {b c : ℝ → Phase} {L : ℝ}

structure Net where
  pt : ℕ → Phase
  dense : DenseRange pt

theorem net_in {S : Set Phase} (hs : Dense S) :
    ∃ N : Net, ∀ n, N.pt n ∈ S := by
  letI : Nonempty S := hs.nonempty.to_subtype
  exact ⟨⟨_,hs.denseRange_val.comp (TopologicalSpace.denseRange_denseSeq S)
    continuous_subtype_val⟩,fun n => (TopologicalSpace.denseSeq S n).property⟩

def mesh (n : ℕ) := 1/((n:ℝ)+1)
theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity
theorem mesh_limit : Tendsto mesh atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

namespace Net
variable (N : Net)

def idx (n : ℕ) (x : Phase) := Nat.find (N.dense.exists_dist_lt x (mesh_pos n))
def approx (n : ℕ) (x : Phase) := N.pt (N.idx n x)

theorem idx_meas (n : ℕ) : Measurable (N.idx n) :=
  measurable_find _ (fun _ => measurableSet_lt (measurable_id.dist measurable_const) measurable_const)

theorem approx_meas (n : ℕ) : Measurable (N.approx n) :=
  (measurable_of_countable N.pt).comp (N.idx_meas _)

theorem dist_lt (n : ℕ) (x : Phase) : dist x (N.approx n x) < mesh n :=
  Nat.find_spec (N.dense.exists_dist_lt x (mesh_pos n))

theorem close (x : Phase) : Tendsto (fun n => N.approx n x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => (dist_comm _ _).trans_le (N.dist_lt n x).le) mesh_limit

def Works (G : Chart H M D ν A χ T) (w : Noise T) : Prop :=
  ∀ n, G.validKey (N.pt n) w

theorem works_meas (G : Chart H M D ν A χ T) :
    MeasurableSet {w | N.Works G w} := by
  simp only [Works,Set.setOf_forall]
  exact MeasurableSet.iInter fun n => G.key_meas _

end Net

theorem Chart.exists_net (G : Chart H M D ν A χ T)
    {μ : Measure Phase} [μ.IsOpenPosMeasure] {Q : Measure (Noise T)} [SFinite Q]
    (h : ∀ᵐ p ∂μ.prod Q, G.validKey p.1 p.2) : ∃ N : Net, ∀ᵐ w ∂Q, N.Works G w := by
  obtain ⟨N,hN⟩ := net_in (Measure.dense_of_ae (Measure.ae_ae_of_ae_prod h))
  exact ⟨N,ae_all_iff.mpr hN⟩

end Kawasaki.Energy

