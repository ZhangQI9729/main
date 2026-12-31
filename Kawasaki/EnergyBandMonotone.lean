import Kawasaki.EnergyHermiteSlope

/-! Global one-sided Lipschitz estimate at fixed Fourier radius after absorbing the Wick counterterm. -/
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


theorem band_cubic_upper (H : Cutoff ρ) (hn : 0 < n) (hp : InBand n p) (hq : InBand n q)
    (hc : 0 ≤ χ) (D M : ℝ) :
    crossWork ρ (matched ρ D n) M χ n (2*n) p q ≤
      6*χ*Chaos.variance ρ D true n * ∑ i ∈ cut (2*n), component ρ n (p-q) i ^ 2 := by
  let V := smoothVariance ρ (matched ρ D n) (2*n)
  have he := cubic_pair_lower V (gridAt ρ M (2*n) p) (gridAt ρ M (2*n) q)
  rw [crossWork_eq H (by omega : n ≤ 2*n),liftLow_difference H hn hp hq M]
  refine (mul_le_mul_of_nonpos_left he (by linarith : -2*χ ≤ 0)).trans_eq ?_
  rw [← liftLow_difference H hn hp hq M,liftLow,waves_two (by unfold quadN; omega)]
  unfold V
  rw [matched_eq H hn]
  ring

theorem linearWork_shift (H : Cutoff ρ) (hn : 0 < n) (hp : InBand n p)
    (ν A χ V : ℝ) :
    linearWork ρ ν A n p + 6*χ*V*(∑ i ∈ cut (2*n), component ρ n p i ^ 2) =
      linearWork ρ ν (A + 3*χ*V) n p := by
  rw [linearWork,linearWork,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold component linearPart
  rw [hp.row_eq H hn le_rfl]
  have := rate_pos i
  field_simp
  ring

def fixedGrowth (ρ : Plane → ℝ) (D ν A χ : ℝ) (n : ℕ) :=
  1/ν * (A + 3*χ*Chaos.variance ρ D true n)^2

theorem band_monotone (H : Cutoff ρ) (hn : 0 < n) (hp : InBand n p) (hq : InBand n q)
    (hν : 0 < ν) (hc : 0 ≤ χ) (D M A : ℝ) :
    linearWork ρ ν A n (p-q) + crossWork ρ (matched ρ D n) M χ n (2*n) p q ≤
      fixedGrowth ρ D ν A χ n * ‖p-q‖^2 := by
  apply (add_le_add le_rfl (band_cubic_upper H hn hp hq hc D M)).trans
  rw [linearWork_shift H hn (hp.sub hq)]
  exact (linearWork_le H hν n _ _).trans (sub_le_self _ (mul_nonneg hν.le (grad_nn _ _)))

end Kawasaki.Energy

