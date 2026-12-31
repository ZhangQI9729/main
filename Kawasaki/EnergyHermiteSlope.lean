import Kawasaki.EnergyFiniteShift

/-! The lower bound −3 C on the derivative of H₃ and its exact discrete pairing on a retained band. -/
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
variable {z : Phase} {v : Noise T} {l : Window T}


theorem hermite_three_deriv (C x : ℝ) :
    HasDerivAt (fun t => Kawasaki.H 3 t C) (3 * Kawasaki.H 2 x C) x ∧
      -3*C ≤ 3 * Kawasaki.H 2 x C := by
  simp only [H_three,H_two]
  constructor
  · convert (hasDerivAt_pow 3 x).sub ((hasDerivAt_id' x).const_mul (3*C)) using 1
    norm_num
    ring
  nlinarith [sq_nonneg x]

theorem hermite_three_lower (C x y : ℝ) :
    -3*C*((x-y)*(x-y)) ≤ (x-y)*(Kawasaki.H 3 x C - Kawasaki.H 3 y C) := by
  rw [H_three,H_three,← sub_nonneg]
  have hh := mul_nonneg (sq_nonneg (x-y))
    (show 0 ≤ x^2+x*y+y^2 by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg (x+y)])
  convert hh using 1
  ring

theorem cubic_pair_lower {N : ℕ} (C : ℝ) (x y : Grid N → ℝ) :
    -3*C*two (x-y)^2 ≤ dot (x-y) (poly 3 C x - poly 3 C y) := by
  rw [two_sq,dot,dot,gridPair,gridPair,mul_left_comm,Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (sq_nonneg _)
  exact hermite_three_lower C (x i) (y i)

theorem liftLow_difference (H : Cutoff ρ) (hn : 0 < n) (hp : InBand n p) (hq : InBand n q)
    (M : ℝ) :
    liftLow ρ n (2*n) (p-q) = gridAt ρ M (2*n) p - gridAt ρ M (2*n) q := by
  rw [gridAt_diff H (by omega),liftLow_eq H hn (by omega),slice,component,
    (hp.sub hq).row_eq H hn le_rfl,(hp.sub hq).row_eq H (by omega) (by omega)]

end Kawasaki.Energy

