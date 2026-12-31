import Kawasaki.CharacteristicTaylor

/-! Control the sum of the expected Taylor errors by the largest
truncated oscillation on the partition times its quadratic sum. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
open Finset JumpSystem

def meshWeight (M : ℝ → W → ℝ) (u a b : ℝ) (n : ℕ) : W → ℝ :=
  (Finset.range (n+1)).sup' nonempty_range_add_one
    (fun i w => charWeight u (meshInc M a b n i w))

variable (M) (u : ℝ)

omit [MeasurableSpace W] in
theorem meshWeight_le (a b : ℝ) (n : ℕ) (w : W) :
    |meshWeight M u a b n w| ≤ 1 := by
  rw [meshWeight,Finset.sup'_apply]
  apply abs_le.mpr
  constructor
  · exact (neg_nonpos.mpr zero_le_one).trans ((charWeight_nonneg u _).trans
      (le_sup' (fun i => charWeight u (meshInc M a b n i w))
        (show 0 ∈ Finset.range (n+1) by simp)))
  exact sup'_le _ _ fun _ _ => charWeight_le _ _

omit [MeasurableSpace W] in
theorem meshWeight_limit {w : W} (hc : ContinuousOn (fun t => M t w) (Icc a b)) (hab : a ≤ b) :
    Tendsto (fun n => meshWeight M u a b n w) atTop (𝓝 0) := by
  have hx : ContinuousOn (fun t => u * M t w) (Icc a b) := continuousOn_const.mul hc
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hd,he⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [(gap_limit a b).eventually (gt_mem_nhds hd)] with n hn
  obtain ⟨i,hi,hm⟩ := exists_mem_eq_sup' (nonempty_range_add_one (n := n))
    (fun i => charWeight u (meshInc M a b n i w))
  rw [Real.dist_eq,sub_zero,meshWeight,Finset.sup'_apply,hm,abs_of_nonneg (charWeight_nonneg _ _)]
  obtain ⟨hl,hj,hr⟩ := node_bounds hab hi
  have ht := he _ ⟨hl.trans hj,hr⟩ _ ⟨hl,hj.trans hr⟩ (by
    rw [Real.dist_eq,node_sub,abs_of_nonneg (gap_nonneg hab _)]; exact hn)
  rw [Real.dist_eq,← mul_sub] at ht
  exact lt_of_le_of_lt (min_le_right _ _) ht

variable {M}

theorem LinearBracket.meshWeight_tendsto (h : LinearBracket P 𝓕 T M M c)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    Tendsto (fun n => ∫ w, |meshWeight M u a b n w| * squareSum M a b n w ∂P) atTop (𝓝 0) := by
  refine h.squareSum_vanish ha hab hb ?_ (meshWeight_le _ _ _ _) ?_
  · intro n
    apply Finset.measurable_sup'
    intro i hi
    obtain ⟨hl,hm,hr⟩ := node_bounds hab hi
    have hd := (h.left.mart.inc_meas (ha.trans hl) hm (hr.trans hb)).mono (𝓕.le _) le_rfl
    exact measurable_const.min (continuous_abs.measurable.comp (measurable_const.mul hd))
  exact h.left.cont.mono fun w hw => meshWeight_limit M u (hw.mono (Icc_subset_Icc ha hb)) hab

end Kawasaki
