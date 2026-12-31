import Kawasaki.EnergyPowerDerivative

/-! Uniform bounds for the terms in the directional derivative of the Galerkin noise. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}
open Finset
variable {k : Frequency} {j m : ℕ} {U : Spectrum}
open Wick
variable {γ : ℝ} {u : ℝ} {R : ProductRule (1/2) roughOrder C}


def powerCeiling (H : Cutoff ρ) (B : ℝ) :=
  max B ‖Chaos.power H roughOrder 0 0 false 0 0‖

theorem powerCeiling_nonneg (H : Cutoff ρ) (B : ℝ) : 0 ≤ powerCeiling H B :=
  (norm_nonneg _).trans (le_max_right _ _)

theorem sharpOrder_bound (hz : ‖sharpPowers H D n Z‖ ≤ B) (hi : m ≤ 3) :
    ‖sharpOrder H D n Z m‖ ≤ powerCeiling H B := by
  cases m with
  | zero =>
    rw [sharpOrder_zero]
    apply (ContinuousMap.norm_le _ (powerCeiling_nonneg H B)).mpr
    exact fun _ => le_max_right _ _
  | succ m =>
    exact (norm_le_pi_norm (sharpPowers H D n Z) ⟨m,by omega⟩).trans (hz.trans (le_max_left _ _))

theorem pathFactor_bound (H : Cutoff ρ) (R : ProductRule (1/2) roughOrder C) (j : ℕ)
    (v : C(Window T,Little H (1/2))) (z : Paths H T) :
    ‖factorPath H R j v z‖ ≤ (2*H.smoothC*C)^j * ‖v‖^j * ‖z‖ := by
  have := H.smoothC_pos
  have := R.pos
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  apply (product_bound H R (v t) (z t) j).trans
  gcongr
  · exact v.norm_coe_le_norm t
  · exact z.norm_coe_le_norm t

def differentialCost (H : Cutoff ρ) (C B : ℝ) :=
  3 * (2*H.smoothC*C) * powerCeiling H B

theorem differentialCost_nn (H : Cutoff ρ) (R : ProductRule (1/2) roughOrder C) (B : ℝ) :
    0 ≤ differentialCost H C B := by
  have := H.smoothC_pos
  have := R.pos
  have := powerCeiling_nonneg H B
  unfold differentialCost
  positivity

theorem sharpDifferential_bound (R : ProductRule (1/2) roughOrder C)
    (hz : ‖sharpPowers H D n Z‖ ≤ B) (V : Trajectory T) :
    ‖sharpDifferential H R D n Z V‖ ≤ differentialCost H C B * ‖projectedModes H (1/2) n V‖ := by
  have := H.smoothC_pos
  have := R.pos
  have := powerCeiling_nonneg H B
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (differentialCost_nn H R B) (norm_nonneg (projectedModes H (1/2) n V)))).mpr ?_
  intro j
  rw [sharpDifferential]
  refine le_trans (norm_nsmul_le (a := factorPath H R 1 (projectedModes H (1/2) n V)
    (sharpOrder H D n Z j.val)) (n := j.val+1)) ?_
  apply (mul_le_mul_of_nonneg_left (pathFactor_bound H R 1 _ _) (Nat.cast_nonneg _)).trans
  rw [pow_one,pow_one,differentialCost,mul_right_comm (3 * _) (powerCeiling _ _),
    mul_assoc 3,mul_assoc 3]
  have hj : ((j.val+1:ℕ):ℝ) ≤ 3 := by exact_mod_cast (show j.val+1 ≤ 3 by omega)
  gcongr
  exact sharpOrder_bound (m := j.val) hz (by omega)

end Kawasaki.Energy

