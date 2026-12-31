import Kawasaki.EnergyCutoffDirection
import Kawasaki.WickPathLimit

/-! Directional bounds on the cutoff of the supremum of the three stochastic Wick powers. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}
variable {k : Frequency} {j m : ℕ} {U : Spectrum}
open Wick
variable {γ : ℝ} {u : ℝ} {R : ProductRule (1/2) roughOrder C}
variable {r₀ : ℝ} {S : Set ℝ}


def sharpConstant := (mixed_rule (a := 1/8) (s := 1/2) (by norm_num) (by norm_num)).choose

def sharpRule : ProductRule (1/2) roughOrder sharpConstant :=
  (mixed_rule (a := 1/8) (s := 1/2) (by norm_num) (by norm_num)).choose_spec

def sharpLocalizer (H : Cutoff ρ) (D r₀ : ℝ) (n : ℕ) (Z : Trajectory T) :=
  localizer r₀ ‖sharpPowers H D n Z‖

def sharpDirection (S : Set ℝ) (H : Cutoff ρ) (D r₀ : ℝ) (n : ℕ) (Z V : Trajectory T) :=
  localDirection S r₀ (sharpPowers H D n Z) (sharpDifferential H sharpRule D n Z V)

theorem sharpDirection_le (hr : 0 < r₀) (H : Cutoff ρ) (D : ℝ) (n : ℕ) (Z V : Trajectory T) :
    sharpDirection (Ioi 0) H D r₀ n Z V ≤ sharpDirection (Iio 0) H D r₀ n Z V :=
  localDirection_le hr _ _

theorem sharpLocalizer_derivative (hS : S = Ioi 0 ∨ S = Iio 0)
    (H : Cutoff ρ) (D r₀ : ℝ) (n : ℕ) (Z V : Trajectory T) :
    HasDerivWithinAt (fun t : ℝ => sharpLocalizer H D r₀ n (Z + t • V))
      (sharpDirection S H D r₀ n Z V) S 0 :=
  localDirection_deriv (sharpPowers_derivative H sharpRule D n Z V) (by simp) hS r₀

def sharpDirectionCost (H : Cutoff ρ) (hr : 0 < r₀) :=
  localizerCost hr * differentialCost H sharpConstant (2*r₀)

theorem sharpDirectionCost_nn (H : Cutoff ρ) (hr : 0 < r₀) : 0 ≤ sharpDirectionCost H hr :=
  mul_nonneg (localizerCost_pos hr).le (differentialCost_nn H sharpRule _)

theorem sharpDirection_bound (hr : 0 < r₀) (hS : S = Ioi 0 ∨ S = Iio 0)
    (H : Cutoff ρ) (D : ℝ) (n : ℕ) (Z V : Trajectory T) :
    |sharpDirection S H D r₀ n Z V| ≤ sharpDirectionCost H hr * ‖projectedModes H (1/2) n V‖ := by
  by_cases h : ‖sharpPowers H D n Z‖ ≤ 2*r₀
  · refine (localDirection_bound hr _ _ hS).trans ?_
    rw [sharpDirectionCost,mul_assoc]
    exact mul_le_mul_of_nonneg_left (sharpDifferential_bound sharpRule h V) (localizerCost_pos hr).le
  rw [sharpDirection,localDirection_zero hr (not_le.mp h),abs_zero]
  exact mul_nonneg (sharpDirectionCost_nn _ _) (norm_nonneg (projectedModes H (1/2) n V))

theorem sharpLocalizer_diff_bound (hr : 0 < r₀)
    (hv : ‖projectedModes H (1/2) n V‖ ≤ L) (hu : |u| ≤ 1) (Z : Trajectory T) (D : ℝ) :
    |sharpLocalizer H D r₀ n (Z + u • V) - sharpLocalizer H D r₀ n Z| ≤
      |u| * (localizerCost hr * powerIncrementCost H sharpConstant (2*r₀) L) := by
  by_cases h : ‖sharpPowers H D n Z‖ ≤ 2*r₀ ∨ ‖sharpPowers H D n (Z + u • V)‖ ≤ 2*r₀
  · apply (localizer_lipschitz hr _ _).trans
    rw [mul_left_comm |u|]
    exact mul_le_mul_of_nonneg_left (sharpPowers_both sharpRule h hv hu) (localizerCost_pos hr).le
  push Not at h
  rw [sharpLocalizer,sharpLocalizer,localizer_zero hr h.1.le,localizer_zero hr h.2.le,
    sub_self,abs_zero]
  exact mul_nonneg (abs_nonneg _) (mul_nonneg (localizerCost_pos hr).le (powerIncrementCost_nn _ _ _ _))

end Kawasaki.Energy

