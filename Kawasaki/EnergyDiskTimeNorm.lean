import Kawasaki.EnergyDiskL2
import Kawasaki.StationaryTransfer

/-! Conversion of time-Lp convergence of the sharp cutoffs into scalar moment convergence. -/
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
local instance factSixteen : Fact ((1:ℝ≥0∞) ≤ 16) := ⟨by norm_num⟩
local instance factEight : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩

omit [MeasurableSpace W] in
theorem timeLp_power {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : W × ℝ → Rough H}
    (hp : p ≠ ∞) (he : p.toReal = l)
    (hu : MemLp (fun t => U (ω,t)) p (timeLaw T)) :
    (∫ t, ‖U (ω,t)‖^l ∂timeLaw T) = ‖asTimeLp (timeLaw T) p U ω‖^l := by
  have hh := timeLp_dist (H := U) (G := fun _ => 0) hp hu MemLp.zero
  rw [he,asTimeLp_eq (G := fun _ => (0 : Rough H)) MemLp.zero] at hh
  simpa using hh.symm

omit [MeasurableSpace W] in
theorem time_moment_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : ℕ → W × ℝ → Rough H}
    {V : W × ℝ → Rough H} (hp : p ≠ ∞) (he : p.toReal = l)
    (hu : ∀ j, MemLp (fun t => U j (ω,t)) p (timeLaw T))
    (h : Tendsto (fun j => asTimeLp (timeLaw T) p (U j) ω) atTop
      (𝓝 (asTimeLp (timeLaw T) p V ω))) :
    ∃ K, Tendsto (fun j => ∫ t, ‖U j (ω,t)‖^l ∂timeLaw T) atTop (𝓝 K) :=
  ⟨_,(h.norm.pow l).congr fun j => (timeLp_power hp he (hu j)).symm⟩

omit [MeasurableSpace W] in
theorem time_cube_tendsto {U : ℕ → W × ℝ → Rough H} {V : W × ℝ → Rough H}
    (hu : ∀ j, MemLp (fun t => U j (ω,t)) 8 (timeLaw T))
    (hv : MemLp (fun t => V (ω,t)) 8 (timeLaw T))
    (h : Tendsto (fun j => asTimeLp (timeLaw T) 8 (U j) ω) atTop
      (𝓝 (asTimeLp (timeLaw T) 8 V ω))) :
    Tendsto (fun j => ∫ t, ‖U j (ω,t)-V (ω,t)‖^2 ∂timeLaw T) atTop (𝓝 0) := by
  refine (eight_limit hu hv ?_).2
  simp_rw [asTimeLp_eq hv,fun j => asTimeLp_eq (hu j)] at h
  exact h

end Kawasaki.Energy

