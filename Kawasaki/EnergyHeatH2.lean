import Kawasaki.EnergyHeatSingularity

/-! Uniform H² bound for an integrated control in the noise coordinates. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}

def smoothingCost (ν T : ℝ) := ν^(-(3:ℝ)/4) * (4*T^((1:ℝ)/4))

theorem heatControl_high (ht : 0 ≤ T) (hν : 0 < ν) (n : ℕ) (X : Trajectory T) (s : Window T) :
    √(highSq n (heatControl ht ν n X s)) ≤ smoothingCost ν T * ‖X‖ := by
  let p := heatControl ht ν n X s
  have hp := highSq_nn n p
  have hs := s.property
  let F (r : ℝ) := ∑ i ∈ cut n, (highFactor i*p i) *
    (highFactor i*relax (ν*rate i^2) s r * unfoldPath ht X r i)
  have hF : Integrable F (timeLaw s) := time_int (continuous_finset_sum _ fun i _ =>
    continuous_const.mul ((continuous_const.mul (relax_cont _ _)).mul
      ((phase_eval i).comp (unfold_cont ht X)))) _
  have he : highSq n p = ∫ r, F r ∂timeLaw s := by
    simpa only [highSq,F,p,pow_two] using heatControl_pairing ht ν n X s p
  have hl : highSq n p ≤ √(highSq n p) *
      (ν^(-(3:ℝ)/4) * (4*s.val^((1:ℝ)/4)) * ‖X‖) := by
    have hm : (∫ r, F r ∂timeLaw s) ≤ ∫ r, √(highSq n p) *
        (ν^(-(3:ℝ)/4) * (s.val-r)^(-(3:ℝ)/4) * ‖X‖) ∂timeLaw s := by
      apply integral_mono_ae hF ((((heat_weight_int hs.1).1.const_mul _).mul_const _).const_mul _)
      rw [timeLaw,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have ht' := sub_pos.mpr hr.2
      exact (heat_sum hν hr.2 p (unfoldPath ht X r) n).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (X.norm_coe_le_norm (DPath.point ht r)) (by positivity)) (sqrt_nonneg _))
    rw [integral_const_mul,integral_mul_const,integral_const_mul,(heat_weight_int hs.1).2] at hm
    exact he.trans_le hm
  change √(highSq n p) ≤ _
  by_cases hz : √(highSq n p) = 0
  · rw [hz,smoothingCost]
    positivity
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hz))
  rw [← sq,sq_sqrt hp]
  refine hl.trans ?_
  unfold smoothingCost
  gcongr
  · exact hs.1
  exact hs.2

end Kawasaki.Energy

