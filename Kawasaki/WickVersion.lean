import Kawasaki.StaticLimit
import Kawasaki.RemoveCutoff

/-! §6 p:stationary-wick. All moments of the same Borel version,
first in a single target regularity. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {h : Cutoff ρ} {s a t D : ℝ}
    {μ : Measure (Little h s)} [IsFiniteMeasure μ] {m : ℕ}

structure WickVersion (μ : Measure (Little h s)) (D : ℝ) (m : ℕ)
    (W : Little h s → Little h a) : Prop where
  meas : Measurable W
  moments : AllLp μ W
  conv : MomentLimit μ (wickField h s a D m) W
  prob : TendstoInMeasure μ (wickField h s a D m) atTop W

theorem wick_version (hu : AllLp μ (fun x => x))
    (hc : MomentCauchy μ (wickField h s a D m)) :
    ∃ W : Little h s → Little h a, WickVersion μ D m W := by
  have h1 (J) : Measurable (wickField h s a D m J) := (wickField_cont _ _ _ _ _ _).measurable
  have h2 (J) : AllLp μ (wickField h s a D m J) := hu.wickField measurable_id a D m J
  obtain ⟨W,hm,u,hst,hl⟩ := borel_versions (fun _ : Unit => μ) _ h1 (fun _ => hc.probability h2)
  obtain ⟨hw,hc'⟩ := hc.limit h1 h2 hm hst (hl ()).1
  exact ⟨W,hm,hw,hc',(hl ()).2⟩

namespace WickVersion
variable {W : Little h s → Little h a} (hw : WickVersion μ D m W)
include hw

theorem first (hu : AllLp μ (fun x => x)) : WickL1 μ D m W := by
  refine ⟨hw.meas,fun J => ((hu.wickField measurable_id a D m J).sub hw.moments).integrable,?_⟩
  simpa only [Real.rpow_one] using hw.conv 1 le_rfl

omit [IsFiniteMeasure μ] in
theorem agrees {V : Little h s → Little h t} (hv : WickVersion μ D m V) :
    ∀ᵐ x ∂μ, coeff h a (W x) = coeff h t (V x) := by
  obtain ⟨u,hu,hw'⟩ := hw.prob.exists_seq_tendsto_ae
  obtain ⟨v,hv',hl⟩ := (hv.prob.comp hu.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hw',hl] with x hx hy
  have h1 := (continuous_pi (coeff_cont h a)).continuousAt.tendsto.comp
    (hx.comp hv'.tendsto_atTop)
  have h2 := (continuous_pi (coeff_cont h t)).continuousAt.tendsto.comp hy
  simp only [Function.comp_def,wickField_coeff] at h1 h2
  exact tendsto_nhds_unique h1 h2

omit [IsFiniteMeasure μ] in
theorem congr {V : Little h s → Little h a} (hm : Measurable V) (he : W =ᵐ[μ] V) :
    WickVersion μ D m V := by
  refine ⟨hm,fun p hp => (hw.moments p hp).ae_eq he,fun p hp => ?_,?_⟩
  · exact (hw.conv p hp).congr' (Eventually.of_forall fun n => integral_congr_ae
      (he.mono fun x hx => by simp only [hx]))
  · exact hw.prob.congr_right he

end WickVersion
end Kawasaki
