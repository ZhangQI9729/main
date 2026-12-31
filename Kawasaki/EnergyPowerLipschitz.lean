import Kawasaki.EnergyPowerIncrement

/-! A symmetric estimate when at least one endpoint belongs to the localization region. -/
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


def powerIncrementCost (H : Cutoff ρ) (C B L : ℝ) :=
  ∑ j : Fin 3, |orderCost H C B L (j.val+1)|

theorem powerIncrementCost_nn (H : Cutoff ρ) (C B L : ℝ) : 0 ≤ powerIncrementCost H C B L :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem sharpPowers_increment (R : ProductRule (1/2) roughOrder C)
    (hz : ‖sharpPowers H D n Z‖ ≤ B) (hv : ‖projectedModes H (1/2) n V‖ ≤ L)
    (hu : |u| ≤ 1) :
    ‖sharpPowers H D n (Z + u • V) - sharpPowers H D n Z‖ ≤
      |u| * powerIncrementCost H C B L := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (abs_nonneg u) (powerIncrementCost_nn H C B L))).mpr ?_
  intro i
  have hi : orderCost H C B L (i.val+1) ≤ powerIncrementCost H C B L :=
    (le_abs_self _).trans (single_le_sum (f := fun j : Fin 3 => |orderCost H C B L (j.val+1)|)
      (fun _ _ => abs_nonneg _) (mem_univ i))
  exact (order_increment_bound R hz hv (by omega : i.val+1 ≤ 3) hu).trans
    (mul_le_mul_of_nonneg_left hi (abs_nonneg _))

theorem sharpPowers_both (R : ProductRule (1/2) roughOrder C)
    (hz : ‖sharpPowers H D n Z‖ ≤ B ∨ ‖sharpPowers H D n (Z + u • V)‖ ≤ B)
    (hv : ‖projectedModes H (1/2) n V‖ ≤ L) (hu : |u| ≤ 1) :
    |‖sharpPowers H D n (Z + u • V)‖ - ‖sharpPowers H D n Z‖| ≤
      |u| * powerIncrementCost H C B L := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rcases hz with hz|hz
  · exact sharpPowers_increment R hz hv hu
  have h := sharpPowers_increment R hz hv (by rwa [abs_neg] : |-u| ≤ 1)
  rw [neg_smul,← sub_eq_add_neg,add_sub_cancel_right,abs_neg] at h
  exact (norm_sub_rev (sharpPowers H D n (Z + u • V)) (sharpPowers H D n Z)).le.trans h

end Kawasaki.Energy

