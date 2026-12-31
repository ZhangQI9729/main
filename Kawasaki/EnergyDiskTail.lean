import Kawasaki.EnergyDiskEnergy

/-! Strong convergence of the sharp orthogonal projections, uniformly on every continuous phase-space path. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}
variable {k : Frequency} {V : ℝ}

theorem disk_distance (n : ℕ) (p : Phase) :
    ‖diskPhase n p - p‖^2 = ‖p‖^2 - sharpMass n p := by
  have he : (fun i => (diskPhase n p-p : Phase) i ^ 2 + (diskPhase n p i)^2) =
      (fun i => (p i)^2) := by
    funext i
    rw [lp.coeFn_sub,Pi.sub_apply]
    by_cases hi : i ∈ cut n
    · rw [diskPhase_keep hi]; ring
    rw [diskPhase_band n p i hi]; ring
  have hh := (phase_square (diskPhase n p-p)).add (phase_square (diskPhase n p))
  have hm : ‖diskPhase n p‖^2 = sharpMass n p := by
    rw [← (diskPhase_band n p).square]
    exact Finset.sum_congr rfl fun i hi => congrArg (· ^ 2) (diskPhase_keep hi p)
  rw [eq_sub_iff_add_eq,← hm]
  apply HasSum.unique hh
  simpa only [Pi.add_def,he] using (phase_square p)

theorem diskPath_limit (X : Trajectory T) : Tendsto (fun n => diskPath n X) atTop (𝓝 X) := by
  have hl := (massTail_limit X).sqrt
  rw [sqrt_zero] at hl
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => dist_nonneg) fun n => ?_
  rw [dist_eq_norm]
  apply (ContinuousMap.norm_le _ (sqrt_nonneg _)).mpr
  intro s
  apply le_sqrt_of_sq_le
  change ‖diskPhase n (X s) - X s‖^2 ≤ _
  rw [disk_distance]
  exact (le_abs_self _).trans ((massPath X - prefixMass X n).norm_coe_le_norm s)

def DiskControl (ht : 0 ≤ T) (C D M ν A χ : ℝ) (φ : ℕ → ℕ) (Y : Trajectory T)
    (Q : ℝ → Rough H) :=
  (∃ K, ∀ᶠ j in atTop, diskBudget ht H C D M ν A χ (φ j) Y ≤ K) ∧
    Tendsto (fun j => diskDefect ht D M (φ j) Y Q) atTop (𝓝 0)

end Kawasaki.Energy

