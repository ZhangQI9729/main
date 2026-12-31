import Kawasaki.EnergyVarianceMatch

/-! The actual sharp Wick triple bounds the three noise factors on the Galerkin quadrature grid. -/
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

def sharpPowers (H : Cutoff ρ) (D : ℝ) (n : ℕ) (Z : Trajectory T) (j : Fin 3) : Paths H T :=
  Wick.pathPower H roughOrder D (j.val+1) true n (centeredPath Z)

theorem sharpPowers_data (H : Cutoff ρ) (hn : 0 < n) (D : ℝ) (Z : Trajectory T)
    (j : Fin 3) (s : Window T) :
    data (sharpPowers H D n Z j s) =
      wickApprox ρ (matched ρ D n) (j.val+1) (2*n) (spectrum 0 (diskPath n Z s)) := by
  change coeff H _ (Chaos.power H _ D _ true _ (spectrum 0 (Z s))) =
    wickApprox _ _ _ _ (spectrum 0 (diskPhase n (Z s)))
  rw [Chaos.power_coeff,disk_power H hn]

def sharpCap (M U : ℝ) := meanLoad M (quadCost*U)

theorem sharp_noise (H : Cutoff ρ) (hn : 0 < n) (D M : ℝ) (Z : Trajectory T) (s : Window T)
    (hu : ∀ j, ‖sharpPowers H D n Z j s‖ ≤ U) :
    NoiseBound ρ (matched ρ D n) M (sharpCap M U) (2*n) (diskPath n Z s) := by
  have he (j : Fin 3) :
      size ρ (poly (j.val+1) (smoothVariance ρ (matched ρ D n) (2*n))
        (gridAt ρ 0 (2*n) (diskPath n Z s))) ≤ quadCost*U := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hu j) quad_pos.le)
    apply size_spec H
    have hi : 2*(j.val+1)*(2*n) ≤ quadN (2*n) := by
      have hh := Nat.mul_le_mul_right (2*n) (show 2*(j.val+1) ≤ 6 by omega)
      unfold quadN
      omega
    rw [gridAt,nodes_wick H (spectrum_real _ _) hi,← sharpPowers_data H hn]
    exact little_bound _ _ _
  have hz := he 0
  have hh : poly (Fin.val (0 : Fin 3)+1) (smoothVariance ρ (matched ρ D n) (2*n))
      (gridAt ρ 0 (2*n) (diskPath n Z s)) = gridAt ρ 0 (2*n) (diskPath n Z s) := by
    funext i
    exact H_one _ _
  rw [hh] at hz
  unfold NoiseBound
  rw [gridAt_mass H (by omega) M]
  exact mean_load H M hz (he 1) (he 2)

end Kawasaki.Energy

