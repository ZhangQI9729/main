import Kawasaki.EnergyHeatResponse
import Kawasaki.MildFreeScale

/-! Smoothing from H⁻¹ to H² with the integrable singularity t^(-3/4), uniformly in the projection. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}

def highFactor (i : RealMode) := rate i * √(rate i)
def highSq (n : ℕ) (p : Phase) := ∑ i ∈ cut n, (highFactor i * p i)^2

theorem highSq_nn (n : ℕ) (p : Phase) : 0 ≤ highSq n p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem heat_gain (hν : 0 < ν) (hs : s < t) (i : RealMode) :
    highFactor i * relax (ν*rate i^2) t s ≤ ν^(-(3:ℝ)/4)*(t-s)^(-(3:ℝ)/4) := by
  have hr := rate_pos i
  have hu := sub_pos.mpr hs
  have he := exp_rpow_le_one (by positivity : 0 ≤ ν*rate i^2*(t-s))
    (by norm_num : (3:ℝ)/4 ∈ Icc (0:ℝ) 1)
  have hh : (rate i^2) ^ ((3:ℝ)/4) = highFactor i := by
    rw [← Real.rpow_natCast_mul hr.le,show ((2:ℕ):ℝ)*((3:ℝ)/4) = 1+1/2 by norm_num,
      Real.rpow_add hr,Real.rpow_one,← Real.sqrt_eq_rpow]
    rfl
  rw [Real.mul_rpow (by positivity) hu.le,Real.mul_rpow hν.le (sq_nonneg _),hh] at he
  rw [neg_div,Real.rpow_neg hν.le,Real.rpow_neg hu.le,← mul_inv,← one_div,
    le_div_iff₀ (by positivity),relax,neg_mul]
  exact (le_of_eq (by ring)).trans he

theorem heat_sum (hν : 0 < ν) (hs : s < t) (p q : Phase) (n : ℕ) :
    (∑ i ∈ cut n, (highFactor i*p i)*(highFactor i*relax (ν*rate i^2) t s*q i)) ≤
      √(highSq n p) * (ν^(-(3:ℝ)/4)*(t-s)^(-(3:ℝ)/4)*‖q‖) := by
  let R := ν^(-(3:ℝ)/4)*(t-s)^(-(3:ℝ)/4)
  have hu := sub_pos.mpr hs
  have hR : 0 ≤ R := by unfold R; positivity
  apply (Real.sum_mul_le_sqrt_mul_sqrt (cut n) _ _).trans
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  refine (sqrt_le_iff.mpr ⟨mul_nonneg hR (norm_nonneg q),?_⟩)
  rw [mul_pow,← (phase_square q).tsum_eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((phase_square q).summable.sum_le_tsum (cut n) (fun _ _ => sq_nonneg _)) (sq_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by unfold highFactor relax; have := rate_pos i; positivity) (heat_gain hν hs i) 2) (sq_nonneg _)

end Kawasaki.Energy

