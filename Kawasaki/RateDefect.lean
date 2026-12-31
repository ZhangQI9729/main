import Kawasaki.RowBall
import Kawasaki.AuxApprox

/-! Quantitative comparison of the corrected rates with the unit
rate. The error is controlled by a single rough field norm. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}
variable {B D r : ℝ}
variable {w : State N}

theorem rough_Y (K : Kac (Grid N)) (δ : ℝ) (w : State N) : ‖w.2‖ ≤ rough K δ w := by
  unfold rough; linarith [norm_nonneg (noise K δ w),norm_nonneg (K.rescaled δ w.1)]

theorem rough_Z (K : Kac (Grid N)) (δ : ℝ) (w : State N) : ‖noise K δ w‖ ≤ rough K δ w := by
  unfold rough; linarith [norm_nonneg w.2,norm_nonneg (K.rescaled δ w.1)]

theorem rough_X (K : Kac (Grid N)) (δ : ℝ) (w : State N) : ‖K.rescaled δ w.1‖ ≤ rough K δ w := by
  unfold rough; linarith [norm_nonneg w.2,norm_nonneg (noise K δ w)]

theorem rough_project (K : Kac (Grid N)) (δ : ℝ) (hu : u ∈ ball N) (w : State N) :
    |project K δ u w| ≤ rough K δ w :=
  (mass_eval _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (rough_Z K δ w))

theorem rough_field (K : Kac (Grid N)) (hd : 0 < δ) (w : State N) :
    K.maxField w.1 ≤ δ*rough K δ w := by
  apply sup'_le
  intro x _
  have he := (norm_le_pi_norm (K.rescaled δ w.1) x).trans (rough_X K δ w)
  rw [Real.norm_eq_abs,Kac.rescaled,abs_div,abs_of_pos hd] at he
  exact (div_le_iff₀' hd).mp he

theorem Scale.mean (a : Scale K β θ Q δ m c B) (hm : mag σ = m) :
    |spinMean σ| ≤ B*δ := by
  have he := a.mass
  rw [abs_div,abs_of_pos a.hd,div_le_iff₀ a.hd] at he
  rw [spinMean,hm]; exact he

def targetCost (B : ℝ) := 2 + (B+2)/slopeMin 5

def deviationCost (B : ℝ) := targetCost B / auxFloor + rateCost*(B+2)

theorem targetCost_pos (hB : 0 < B) : 0 < targetCost B := by
  have := slopeMin_pos 5; unfold targetCost; positivity

theorem deviationCost_pos (hB : 0 < B) : 0 < deviationCost B := by
  have := rateCost_pos; have := auxFloor_pos; have := targetCost_pos hB
  unfold deviationCost; positivity

theorem Scale.target (a : Scale K β θ Q δ m c B) (hm : mag w.1 = m) :
    K.targetSize w.1 ≤ targetCost B * (δ*rough K δ w) := by
  have hs := (a.mean hm).trans (le_mul_of_one_le_right
    (mul_pos a.hB a.hd).le (rough_one K δ w))
  have hf := rough_field K a.hd w
  rw [Kac.targetSize,targetCost,add_mul,div_mul_eq_mul_div]
  exact add_le_add (by linarith) (div_le_div_of_nonneg_right (by linarith) (slopeMin_pos _).le)

theorem Scale.rate_defect (a : Scale K β θ Q δ m c B) (hm : mag w.1 = m) :
    K.rateDeviation w.1 ((B+1)*δ^2) ≤ deviationCost B * (δ*rough K δ w) := by
  have hn : (0:ℝ) < Fintype.card (Grid N) := by positivity
  have he : 1 / (Fintype.card (Grid N):ℝ) ≤ δ^2 := by
    rw [div_le_iff₀' hn,← a.hq]; exact a.large
  have hl : δ^2 ≤ δ*rough K δ w := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (a.unit.trans (rough_one _ _ _)) a.hd.le
  rw [Kac.rateDeviation,deviationCost,add_mul (_/auxFloor),div_mul_eq_mul_div,mul_assoc rateCost]
  exact add_le_add (div_le_div_of_nonneg_right (a.target hm) auxFloor_pos.le)
    (mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hl a.hB.le])
      rateCost_pos.le)

end Kawasaki.Auxiliary
