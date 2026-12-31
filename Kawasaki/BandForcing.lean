import Kawasaki.ModePayment

/-! Negative Sobolev control of the rescaled forcing in each band.
The positive gain on the squared band is 7/2, strictly larger than 3. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
open Refresh (hat hat_zero hat_add hat_scale hat_inv hat_sq hat_apply)
open scoped ComplexConjugate
variable {L : ℝ}

def regularPrice (c L B s : ℝ) := bandCost L B c^2 * sobConstant^|-s|

theorem regularPrice_pos (hc : 0 < c) (hL : 0 < L) (hB : 0 < B) (s : ℝ) :
    0 < regularPrice c L B s := by
  have := bandCost_pos hL hB hc
  have := sobConstant_pos
  unfold regularPrice; positivity

theorem band_omega (H : Cutoff ρ) (hj : j ∈ gridLevels N) (hs : s ≤ 1/4) (c L B : ℝ)
    (f : Grid N → ℝ) :
    dyadicWeight (7/2) j * (bandFactor L B c j ^ 2 * bandSq ρ j f) ≤
      regularPrice c L B s * gridHSq (-s) (cx f) := by
  have he : dyadicWeight (7/2) j * (dyadicWeight (-2) j)^2 ≤ dyadicWeight (2*(-s)) j := by
    rw [← weight_sq,← weight_add,weight_rpow,weight_rpow]
    exact rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
  have ht : dyadicWeight (2*(-s)) j * bandSq ρ j f ≤ sobConstant^|-s| * gridHSq (-s) (cx f) := by
    rw [bandSq_eq]
    apply le_trans _ (H.grid_sobolev _ _).2
    exact single_le_sum (f := fun i => dyadicWeight (2*(-s)) i *
      gridL2Sq (gridBlock ρ i (cx f))) (fun i _ => mul_nonneg
        (Kawasaki.weight_pos _ _).le (gridL2_nonneg _)) hj
  rw [regularPrice]
  have hu := (mul_le_mul_of_nonneg_right he (bandSq_nonneg _ _ f)).trans ht
  unfold bandFactor
  linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (bandCost L B c))]

def weightedBand (ρ : Plane → ℝ) (j : ℕ) (y : Grid N → ℝ) :=
  dyadicWeight (7/2) j * bandSq ρ j y

def weightedSlope (K : Kac (Grid N)) (β Q δ : ℝ) (ρ : Plane → ℝ) (j : ℕ) (w : State N) :=
  dyadicWeight (7/2) j * bandWork ρ j w.2 (velocity K β 1 Q δ w.1 w.2)

theorem weighted_nonneg (ρ : Plane → ℝ) (j : ℕ) (y : Grid N → ℝ) :
    0 ≤ weightedBand ρ j y :=
  mul_nonneg (Kawasaki.weight_pos _ _).le (bandSq_nonneg _ _ _)

theorem Scale.weighted (a : Scale K β 1 Q δ m c B) (h : Smoothing K Q L)
    (hL : 0 < L) (H : Cutoff ρ) (hj : j ∈ gridLevels N)
    (hs : s ≤ 1/4) (hy : ∑ i, w.2 i = 0) :
    weightedSlope K β Q δ ρ j w ≤
      bandRate Q c j * (regularPrice c L B s * gridHSq (-s) (cx (force K β 1 Q δ w.1)) -
        weightedBand ρ j w.2) := by
  apply (mul_le_mul_of_nonneg_left (a.band_damping h hL H hj w.1 hy)
    (Kawasaki.weight_pos _ _).le).trans
  rw [mul_left_comm,mul_sub (dyadicWeight _ _)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (band_omega H hj hs c L B _) le_rfl) (bandRate_pos a.hQ a.pos j).le

end Kawasaki.Auxiliary
