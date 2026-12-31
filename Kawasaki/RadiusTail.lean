import Kawasaki.CanonicalRadius
import Kawasaki.CutoffTriangle

/-! The difference between a cutoff at R and the smooth cutoff at its integer part tends to zero in Lᵖ. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
open Chaos
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {D M s a d ν A χ p T : ℝ} {m : ℕ}
    {W : Type} [MeasurableSpace W] {P Q : Measure W}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {μ γ : Measure (Little H (-1))} [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    {Y : FieldVersions H W} {U V : WickMap H} {F : Little H (-1) → Little H (-s)}
    {r : ℕ → ℝ} {Φ : ProbabilityMeasure Spectrum}

omit [IsProbabilityMeasure μ] in
theorem RadiusLimits.tail (h : RadiusLimits μ D m F) (hf : WickVersion μ D m F)
    (b : Bool) (hp : 1 ≤ p) :
    Tendsto (fun R => eLpNorm (radiusCut H s D m false ⌊R⌋₊ - radiusCut H s D m b R)
      (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hl := (h.elp hf false hp).comp (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop (α := ℝ)))
  have hr := h.elp hf b hp
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hpos := ENNReal.half_pos hε.ne'
  filter_upwards [hl.eventually (gt_mem_nhds hpos),hr.eventually (gt_mem_nhds hpos)]
    with R h₁ h₂
  have hh (c i) : AEStronglyMeasurable (radiusCut H s D m c i - F) μ := ((radius_meas H s D m c i).sub hf.meas).aestronglyMeasurable
  rw [← sub_sub_sub_cancel_right (radiusCut H s D m false ⌊R⌋₊) (radiusCut H s D m b R) F]
  exact (eLpNorm_sub_le (hh _ _) (hh _ _) hp').trans
    ((add_le_add h₁.le h₂.le).trans_eq (ENNReal.add_halves _))

end Kawasaki.Wick

