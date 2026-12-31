import Kawasaki.TimeLp

/-! Passing convergence in probability to approximations that are almost surely close in a power of the metric. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
variable {W E : Type} [MeasurableSpace W] [MetricSpace E]
  {P : Measure W} [IsFiniteMeasure P] {X Y : ℕ → W → E} {Z : W → E}

theorem distance_power {p : ℝ} (hp : 0 < p) (h : TendstoInMeasure P X atTop Z)
    (hm : ∀ i, Measurable (fun w => dist (Y i w) (X i w) ^ p))
    (ha : ∀ᵐ w ∂P, Tendsto (fun i => dist (Y i w) (X i w) ^ p) atTop (𝓝 0)) :
    TendstoInMeasure P Y atTop Z := by
  have ht := tendstoInMeasure_of_tendsto_ae (fun i => (hm i).aestronglyMeasurable) ha
  rw [tendstoInMeasure_iff_dist] at h ht ⊢
  intro ε hε
  have hh := half_pos hε
  have hu := (ht ((ε/2)^p) (by positivity)).add (h _ hh)
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => zero_le _) (fun i => le_trans (measure_mono ?_) (measure_union_le _ _))
  intro w hw
  simp only [mem_setOf_eq,mem_union,Real.dist_eq,sub_zero,
    abs_of_nonneg (Real.rpow_nonneg (dist_nonneg : 0 ≤ dist (Y i w) (X i w)) p)] at hw ⊢
  refine or_iff_not_imp_right.mpr fun hn => Real.rpow_le_rpow hh.le ?_ hp.le
  linarith [dist_triangle (Y i w) (X i w) (Z w)]

end Kawasaki

