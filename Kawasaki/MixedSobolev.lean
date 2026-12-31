import Kawasaki.SobolevOrder

/-! Sobolev control of the mixed terms for a fixed probability exponent.
The spatial exponent can be reduced as the probability exponent grows. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
variable {u v b L : ℝ}
namespace Ensemble
variable (S : Ensemble)

def errField (n : ℕ) (w : State (S.size n)) :=
  residual (S.K n) (S.β n) (S.Q n) (S.δ n) S.D S.r (S.C n) w.1

def forcing (n : ℕ) (w : State (S.size n)) :=
  force (S.K n) (S.β n) 1 (S.Q n) (S.δ n) w.1

def shiftedW (j n : ℕ) (w : State (S.size n)) := wick (S.C n) j (S.Zm n w)

theorem remainder_sob (hp : 0 < p) (hs : 0 < s) : S.SobOrder (-s) p S.errField := by
  have hi := ((Moments.const (residualCost S.D S.r S.B)).mul (S.loss 5).moments).pow 2
  apply AtOrder.mono (S := S) (hi p hp)
  filter_upwards [S.scales,S.laws] with n a h
  filter_upwards [h.sector] with w hw
  rw [abs_of_nonneg (gridHSq_nonneg _ _)]
  apply (gridHSq_mono (neg_nonpos.mpr hs.le) _).trans
  have he : gridHSq 0 (cx (S.errField n w)) = momentGrid (S.errField n w) 2 := by
    rw [← av_cx,gridL2_fourier]
    simp only [gridHSq,Real.rpow_zero,one_mul]
  rw [he]
  apply le_trans _ (le_abs_self _)
  exact av_le fun i => pow_le_pow_left₀ (abs_nonneg _) (a.residual_bound hw i) 2

variable (H : Cutoff ρ) (hp : 0 < p)
    (hs : 0 < s) (hs' : s ≤ 1) (hg : 2*s < gain (2*p))
include H hp hs hs' hg

theorem mixed_sob (q : ℕ) (hj : j ≤ 3) :
    S.SobOrder (-s) p (fun n w => S.Y n w^q * S.shiftedW j n w) := by
  obtain ⟨A,_,ha⟩ := sob_product H hs hs'
  have hz : Moments atTop S.P (fun n w => gn ρ (-(s/2)) (S.shiftedW j n w)) :=
    S.shifted H (half_pos hs) hj
  have hu : S.AtOrder (2*p) (fun n w => gn ρ (-(s/2)) (S.shiftedW j n w)^2) :=
    hz.pow 2 _ (by positivity)
  apply ((hu.scale A).mul (S.power_sob H (show 0 < 2*p by positivity) q hg)).mono
  filter_upwards [S.hn.eventually (eventually_ge_atTop 16)] with n hn
  refine ae_of_all _ fun w => ?_
  rw [abs_of_nonneg (gridHSq_nonneg _ _)]
  exact (ha _ hn _ _).trans (le_abs_self _)

theorem y_sob (q : ℕ) : S.SobOrder (-s) p (fun n w => S.Y n w^q) := by
  have he : S.shiftedW 0 = fun n _ => (1 : Grid (S.size n) → ℝ) := rfl
  simpa only [he,mul_one] using S.mixed_sob H hp hs hs' hg q (by decide : 0 ≤ 3)

theorem z_sob (hj : j ≤ 3) : S.SobOrder (-s) p (S.shiftedW j) := by
  simpa only [pow_zero,one_mul] using S.mixed_sob H hp hs hs' hg 0 hj

end Ensemble
end Kawasaki.Auxiliary
