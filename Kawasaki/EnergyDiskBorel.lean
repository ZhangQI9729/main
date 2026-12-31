import Kawasaki.EnergyStationaryDisk

/-! Borel measurability of the sharp Galerkin comparison on the path and input spaces. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {x y z : Phase} {w u : Noise T} {b c : ℝ → Phase} {L : ℝ}
variable {ht : 0 ≤ T} {m n l : ℕ} {F : WickMap H} {ψ : ℕ → ℕ} {ω : W}
  {B : RealMode → ℝ → W → ℝ} {Q : ℝ → Rough H} {X : Trajectory T}
attribute [local instance] factSixteen factEight

theorem diskControl_meas (ht : 0 ≤ T) (H : Cutoff ρ) (C D M ν A χ : ℝ) (φ ψ : ℕ → ℕ) :
    MeasurableSet {p : Paths H T | DiskControl ht C D M ν A χ ψ
      (viewPath p) (selectedCube ht D χ φ p)} := by
  have he : Measurable (fun q : Paths H T × ℝ => unfoldPath ht (viewPath q.1) q.2) :=
    (loc_cont H).measurable.comp (extend_joint ht)
  refine MeasurableSet.inter ?_ ?_
  · apply bounded_meas (f := fun j (p : Paths H T) => diskBudget ht H C D M ν A χ (ψ j)
      (viewPath p))
    intro j
    exact ((diskRate_cont H C D M ν A χ (ψ j)).measurable.comp he).stronglyMeasurable.integral_prod_right'.measurable
  apply measurableSet_tendsto_fun (l := atTop) (g := fun _ => 0) (f := fun j (p : Paths H T) =>
    diskDefect ht D M (ψ j) (viewPath p) (selectedCube ht D χ φ p)) _ measurable_const
  intro j
  have hh := (approx_cont H (wide (ψ j))).measurable.comp (selectedCube_meas ht H D χ φ)
  have ha := (diskBlock_cont H D M 3 (ψ j)).measurable.comp he
  exact ((hh.sub ha).norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

namespace Chart
variable (G : Chart H M D ν A χ T)

def diskKey (ψ : ℕ → ℕ) (x : Phase) (w : Noise T) :=
  G.validKey x w ∧ DiskControl G.ht G.C D M ν A χ ψ (G.traceAt x w) (G.cube x w)

theorem disk_key_meas (ψ : ℕ → ℕ) :
    MeasurableSet {key : Phase × Noise T | G.diskKey ψ key.1 key.2} :=
  (legal_meas G.ht H M D A χ G.hn G.seq).inter
    (G.path_meas (diskControl_meas G.ht H G.C D M ν A χ G.φ ψ))

theorem tracks (h : G.validKey x w) :
    Tracks G.ht M D ν A χ G.φ x w (G.traceAt x w) (G.raw x w) (G.cube x w) :=
  ⟨G.ready h,fun _ => rfl,(G.trace_eq x w ⟨0,le_rfl,G.ht⟩).trans (G.initial h),G.observe h⟩

theorem disk_convergence (h : G.diskKey ψ x w) (hc : 0 < χ)
    (hψ : Tendsto ψ atTop atTop) {R : ℕ → Trajectory T}
    (hr : ∀ᶠ j in atTop, Galerkin G.ht ρ D M ν A χ (ψ j) x w (R j)) :
    Tendsto R atTop (𝓝 (G.traceAt x w)) :=
  h.2.convergence (G.tracks h.1) G.dual G.hn hc hψ hr

end Chart

end Kawasaki.Energy

