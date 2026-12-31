import Kawasaki.EnergyMeanBudget
import Kawasaki.EnergyCoerciveWork
import Kawasaki.EnergyWickTriple

/-! The path norm controls all three shifted noise factors on every sufficiently large grid. -/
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

theorem gridAt_mass (H : Cutoff ρ) (hn : 0 < n) (M : ℝ) (p : Phase) :
    gridAt ρ M n p = (fun _ => M) + gridAt ρ 0 n p := by
  rw [gridAt,gridAt,nodes_mass H hn,nodes_mass H hn]
  simp
  rfl

theorem gridAt_wick (H : Cutoff ρ) (D : ℝ) (φ : ℕ → ℕ) (Z : Trajectory T)
    (n : ℕ) (s : Window T) (j : Fin 3) :
    size ρ (poly (j.val+1) (smoothVariance ρ D (φ n)) (gridAt ρ 0 (φ n) (Z s))) ≤
      quadCost * ‖smoothPowers H D φ Z j n‖ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((smoothPowers H D φ Z j n).norm_coe_le_norm s) quad_pos.le)
  apply size_spec H
  have hi : 2*(j.val+1)*φ n ≤ quadN (φ n) := by
    have hh := Nat.mul_le_mul_right (φ n) (show 2*(j.val+1) ≤ 6 by omega)
    unfold quadN
    omega
  rw [gridAt,nodes_wick H (spectrum_real _ _) hi,← smoothPowers_data]
  exact little_bound _ _ _

theorem WickTriple.noise_bound (hw : WickTriple D φ Z W) (hφ : Tendsto φ atTop atTop)
    (hU : ‖W‖ ≤ U) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ s, NoiseBound ρ D M (meanLoad M (quadCost*(U+1))) (φ n) (Z s) := by
  have hh (j : Fin 3) : ∀ᶠ n in atTop, ‖smoothPowers H D φ Z j n‖ ≤ U+1 :=
    (hw j).norm.eventually (ge_mem_nhds ((norm_le_pi_norm W j).trans_lt
      (lt_add_of_le_of_pos hU zero_lt_one)))
  filter_upwards [eventually_all.mpr hh,hφ.eventually (eventually_gt_atTop 0)] with n hn hn' s
  have he (i : Fin 3) :=
    (gridAt_wick H D φ Z n s i).trans (mul_le_mul_of_nonneg_left (hn i) quad_pos.le)
  have hz := he 0
  have hh : poly (Fin.val (0 : Fin 3)+1) (smoothVariance ρ D (φ n)) (gridAt ρ 0 (φ n) (Z s)) =
      gridAt ρ 0 (φ n) (Z s) := by
    funext i
    exact H_one _ _
  rw [hh] at hz
  unfold NoiseBound
  rw [gridAt_mass H hn' M]
  exact mean_load H M hz (he 1) (he 2)

end Kawasaki.Energy

