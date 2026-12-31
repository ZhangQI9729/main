import Kawasaki.EnergyWeakMode

/-! Every trajectory of the extended flow satisfies all Fourier equations. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {x y z : Phase} {w u : Noise T} {b c : ℝ → Phase} {L : ℝ}


structure Solves (ht : 0 ≤ T) (ρ : Plane → ℝ) (M D ν A χ : ℝ) (φ : ℕ → ℕ)
    (x : Phase) (w : Noise T) (X : Trajectory T) : Prop where
  start : X ⟨0,le_rfl,ht⟩ = x
  cubic : 0 < χ → ∀ i, Tendsto (fun n => packedCube ht ρ D M (φ n) i X)
    atTop (𝓝 (renormalized ht ρ D M χ φ i X))
  equation : ∀ i (s : Window T),
    weakNoise ht ν A χ i s X (renormalized ht ρ D M χ φ i X) = w i s

namespace Chart
variable (G : Chart H M D ν A χ T) (N : Net)

theorem valid_weak (hw : N.Works G w) (hx : G.validKey x w)
    (i : RealMode) (s : Window T) :
    weakNoise G.ht ν A χ i s (G.flow N x w) (G.nonlinearity N i x w) = w i s := by
  have he : ∀ r, unfoldPath G.ht (G.flow N x w) r = loc (G.raw x w r) := by
    rw [G.flow_eq N hw hx]; intro r; rfl
  have hu := (weakNoise_obs G.ht (G.ready hx) he ν A i s).trans (G.observe hx i s)
  rcases G.hc.eq_or_lt with hc|hc
  · simpa only [weakNoise,← hc,zero_mul,add_zero] using hu
  rwa [G.renorm_valid N hw hx hc i]

theorem solves (hw : N.Works G w) (x : Phase) :
    Solves G.ht ρ M D ν A χ G.φ x w (G.flow N x w) := by
  refine ⟨G.flow_first N hw x,fun hc i => G.renorm_limit N hw hc i x,?_⟩
  intro i s
  have he : Continuous (fun y => weakNoise G.ht ν A χ i s (G.flow N y w)
      (G.nonlinearity N i y w)) :=
    (weakNoise_cont G.ht ν A χ i s).comp
      ((G.flow_cont N hw).prodMk (G.renorm_cont N hw i))
  exact tendsto_nhds_unique ((he.tendsto _).comp (N.close x)) (tendsto_nhds_of_eventually_eq
    (Eventually.of_forall fun n => G.valid_weak N hw (hw (N.idx n x)) i s))

end Chart

end Kawasaki.Energy

