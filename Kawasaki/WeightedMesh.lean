import Kawasaki.UniformTimes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Deterministic quadrature with arbitrary in-cell tags and an exact
time integral on each cell. -/
open MeasureTheory Filter Set Finset
open scoped Topology NNReal
noncomputable section
namespace Kawasaki
open JumpSystem
namespace OU
variable {f g X M : ℝ → ℝ} {a b c s t T : ℝ}

theorem telescope (hab : a ≤ b) (hg : Continuous g) (n : ℕ) :
    timeSum a b n (fun s t => ∫ r in s..t, g r) = ∫ r in a..b, g r :=
  timeSum_telescope hab n _ (by simp) (fun _ _ _ _ _ =>
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm)

theorem weighted_cell (hst : s ≤ t) (hf : Continuous f) (hg : Continuous g)
    {y ε : ℝ} (he : ∀ r ∈ Icc s t, |f y - f r| ≤ ε) :
    |f y * (∫ r in s..t, g r) - (∫ r in s..t, f r*g r)| ≤ ε * ∫ r in s..t, |g r| := by
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (f := fun r => f y * g r) (g := fun r => f r * g r)
      ((continuous_const.mul hg).intervalIntegrable _ _)
      ((hf.mul hg).intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs hst).trans
    (intervalIntegral.integral_mono_on hst
      (((continuous_const.mul hg).sub (hf.mul hg)).abs.intervalIntegrable _ _)
      ((continuous_const.mul hg.abs).intervalIntegrable _ _) ?_)
  intro r hr
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (he r hr) (abs_nonneg _)

theorem weighted_limit (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (tag : ℝ → ℝ → ℝ) (hp : ∀ s t : ℝ, s ≤ t → tag s t ∈ Set.Icc s t) :
    Tendsto (fun n => timeSum a b n (fun s t => f (tag s t) * ∫ r in s..t, g r))
      atTop (𝓝 (∫ r in a..b, f r*g r)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := ∫ r in a..b, |g r|
  have hc : 0 ≤ C := intervalIntegral.integral_nonneg hab (fun _ _ => abs_nonneg _)
  let u := ε/(C+1)
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨δ,hδ,hf'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn (s := Icc a b)) u hu
  filter_upwards [(gap_limit a b).eventually (gt_mem_nhds hδ)] with n hn
  have he : u*C < ε := calc
    _ < u * (C+1) := mul_lt_mul_of_pos_left (lt_add_one _) hu
    _ = ε := div_mul_cancel₀ _ (by positivity)
  apply lt_of_le_of_lt _ he
  unfold C
  rw [Real.dist_eq,← telescope hab (g := fun r => f r*g r) (hf.mul hg) n,← telescope hab hg.abs n]
  simp only [timeSum,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  obtain ⟨hl,hm,hr⟩ := node_bounds hab hi
  refine weighted_cell hm hf hg ?_
  intro r h
  rw [← Real.dist_eq]
  have hs := Icc_subset_Icc hl hr
  exact (hf' _ (hs (hp _ _ hm)) r (hs h) (lt_of_le_of_lt
    (Real.dist_le_of_mem_Icc (hp _ _ hm) h) (by rw [node_sub]; exact hn))).le

end OU
end Kawasaki
