import Kawasaki.EnergyBandCoordinates

/-! Polynomial dependence of the actual Galerkin cubic on the retained coordinates. -/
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

theorem band_grid_smooth (H : Cutoff ρ) (hn : 0 < n) (M : ℝ) (r : Grid (quadN (2*n))) :
    ContDiff ℝ 1 (fun x : Modes n => gridAt ρ M (2*n) (synthesize n x) r) := by
  have he (x : Modes n) : gridAt ρ M (2*n) (synthesize n x) r =
      M + waves (2*(2*n)) (quadN (2*n)) (amplitudes (synthesize n x)) r := by
    rw [gridAt,nodes_waves H (by omega) (spectrum_real _ _) (spectrum_mean _ _),
      (synthesize_band x).row_eq H (by omega) (by omega)]
  simp_rw [he,waves,series,amplitudes]
  exact contDiff_const.add (ContDiff.sum fun i _ =>
    (contDiff_const.mul (synthesize_coord _ i)).mul contDiff_const)

theorem sharpCube_smooth (H : Cutoff ρ) (hn : 0 < n) (D M : ℝ) (hi : i ∈ cut n) :
    ContDiff ℝ 1 (fun x : Modes n => sharpCube ρ D M n i (synthesize n x)) := by
  have he (x : Modes n) : sharpCube ρ D M n i (synthesize n x) =
      dot (testWave (2*n) i)
        (poly 3 (smoothVariance ρ (matched ρ D n) (2*n)) (gridAt ρ M (2*n) (synthesize n x))) := by
    rw [sharpCube_eq H hn (synthesize_band x),testWave_dot (cut_subset (by omega) hi),
      gridAt,nodes_wick H (spectrum_real _ _) (by unfold quadN; omega)]
    rfl
  simp_rw [he,dot,gridPair,poly,H_three]
  refine contDiff_const.mul (ContDiff.sum fun r _ => contDiff_const.mul ?_)
  exact ((band_grid_smooth H hn M r).pow 3).sub (contDiff_const.mul (band_grid_smooth H hn M r))

theorem synthesize_add (x y : Modes n) :
    synthesize n (x+y) = synthesize n x + synthesize n y := by
  apply lp.ext
  funext i
  by_cases hi : i ∈ cut n
  · simp only [lp.coeFn_add,Pi.add_apply,synthesize_keep _ hi]
  rw [synthesize_band (x+y) i hi,((synthesize_band x).add (synthesize_band y)) i hi]

end Kawasaki.Energy

