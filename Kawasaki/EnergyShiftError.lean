import Kawasaki.EnergyShiftLight

/-! Error from evaluating the enhanced drift on a finer grid in a bounded energy test. -/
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

def driftError (ht : 0 ≤ T) (D M : ℝ) (W : Fin 3 → Paths H T) (m n : ℕ)
    (X Z Y : Trajectory T) (i : RealMode) (t : ℝ) :=
  |component ρ m (unfoldPath ht Y t) i *
    (cubicPath ht ρ D M n i (X+Z) t - shiftedDrift ht M W i X t)|

theorem EnhancedEquation.error_int (hx : EnhancedEquation ht M ν A χ p Z W X)
    (D : ℝ) (m n : ℕ) (Y : Trajectory T) (i : RealMode) :
    Integrable (driftError ht D M W m n X Z Y i) (timeLaw T) := by
  have hi := (time_int (cubicPath_cont ht ρ D M n i (X+Z)) T).sub (hx.drift i)
  exact (hi.bdd_mul ((weightMode ρ m Y i).continuous.comp (DPath.point_cont ht)).aestronglyMeasurable
    (ae_of_all _ fun t => (weightMode ρ m Y i).norm_coe_le_norm (DPath.point ht t))).abs

theorem EnhancedEquation.error_limit (hx : EnhancedEquation ht M ν A χ p Z W X)
    (hw : WickTriple D φ Z W) (hc : 0 < χ) (hφ : Tendsto φ atTop atTop)
    (m : ℕ) (Y : Trajectory T) (i : RealMode) :
    Tendsto (fun n => accum (driftError ht D M W m (φ n) X Z Y i) T) atTop (𝓝 0) := by
  let F := weightMode ρ m Y i
  have h := hw.drift_limit hx.energy hc hφ M i
  have hl := ((tendsto_iff_dist_tendsto_zero.mp h.conv).const_mul ‖F‖)
  simp only [packed_dist,mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun n => accum_nonneg (fun _ => abs_nonneg _) _) fun n => ?_
  rw [← integral_const_mul]
  apply integral_mono (hx.error_int D m (φ n) Y i)
    ((((h.seq n).sub h.target).abs).const_mul _)
  intro t
  rw [driftError,abs_mul]
  exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm (DPath.point ht t)) (abs_nonneg _)

end Kawasaki.Energy

