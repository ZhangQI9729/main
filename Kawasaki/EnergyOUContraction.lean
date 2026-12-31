import Kawasaki.EnergyOUSummable

/-! Synchronous exponential contraction in the whole energy norm on a single full-measure event. -/
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A M T D C K L t : ℝ}
  {ht : 0 ≤ T} {X Y : Trajectory T} {p q : Phase} {i : RealMode} {n : ℕ}
  {w v : Noise T} {φ : ℕ → ℕ}
  {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ m} {B : RealMode → ℝ → W → ℝ} {σ : ℝ} {G : ℝ → ℝ}

theorem stable_decay (hn : 0 < ν) (ha : A < 4*π^2*ν) (ht : 0 ≤ T) (i : RealMode) :
    OU.kernel (OU.damping ν A i) T 0 ≤ OU.kernel (stableConstant ν A) T 0 := by
  have h₀ := (stableConstant_pos hn ha).le
  have h₁ := OU.stable_gap hn ha i
  have h : stableConstant ν A ≤ OU.damping ν A i := calc
    _ ≤ stableConstant ν A * rate i := le_mul_of_one_le_right h₀ (rate_one i)
    _ ≤ ν*rate i - A := stableConstant_le _ _ _
    _ ≤ _ := le_mul_of_one_le_left h₁.le (rate_one i)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_right h (sub_nonpos.mpr ht))

theorem Evolution.ou_contraction (E : Evolution H M D ν A 0 σ T) (hA : A < 4*π^2*ν) :
    ∀ᵐ w ∂E.Q, ∀ p q, ‖E.finish p w - E.finish q w‖ ≤
      OU.kernel (stableConstant ν A) T 0 * ‖p-q‖ := by
  filter_upwards [E.ou_pair] with w hw p q
  apply le_of_sq_le_sq _ (mul_nonneg (exp_pos _).le (norm_nonneg _))
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) (phase_square _) ((phase_square _).mul_left _)
  rw [hw,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (exp_pos _).le (stable_decay E.G.hn hA E.G.ht i) 2) (sq_nonneg _)

end Kawasaki.Energy

