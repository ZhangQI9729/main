import Kawasaki.SteinAC
import Kawasaki.FieldStein
import Kawasaki.GaussianWick
import Kawasaki.WickTransfer

/-! §7, l:gaussian-ac and l:wick-agreement, with the actual marginal
of any fixed-mean stationary reversible solution. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M D s K : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}

theorem lift_ac {E L : Type} [MeasurableSpace E] [MeasurableSpace L]
    {μ η : Measure E} {f : E → L} (hf : MeasurableEmbedding f)
    (ha : μ.map f ≪ η.map f) : μ ≪ η := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs h₀
  have ht := hf.measurableSet_image' hs
  have he : η.map f (f '' s) = 0 := by
    rw [Measure.map_apply hf.measurable ht,Set.preimage_image_eq _ hf.injective,h₀]
  have hu := ha he
  rwa [Measure.map_apply hf.measurable ht,Set.preimage_image_eq _ hf.injective] at hu

variable (h : StationarySolution P Y M a d ν A χ U V)
include h

omit [IsProbabilityMeasure P] in
theorem field_reconstruction :
    P.map Y.initial =
      ((P.map (Y.field zero_lt_one 0)).map (coordinates H (-1))).map (assemble (M:ℂ)) := by
  rw [Measure.map_map (OU.assemble_meas _) (coordinates_cont _ _).measurable,
    Measure.map_map ((OU.assemble_meas _).comp (coordinates_cont _ _).measurable)
      (Y.measurable zero_lt_one _)]
  apply Measure.map_congr
  filter_upwards [h.mass] with w hw
  have hu := hw 0 le_rfl 1 zero_lt_one
  change Y.initial w = assemble (M:ℂ) (coordinates H (-1) (Y.field zero_lt_one 0 w))
  rw [coordinates_eq,← hu.1,assemble_read hu.2]
  rfl

variable (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν)
include ha hd hν

theorem modes_ac :
    (P.map (Y.field zero_lt_one 0)).map (coordinates H (-1)) ≪
      Quadratic.product (weight (wickScale a d ν)) := by
  haveI := Measure.isProbabilityMeasure_map (Y.measurable zero_lt_one 0).aemeasurable (μ := P)
  exact stein_ac (RealMode.weight_pos (Wick.scale_pos ha hd hν))
    (coordinates_cont H (-1)).measurable
    (fun S => field_stein h ha hd hν (j := fun i : S => i.val) Subtype.val_injective)
      (fisher h ha hd hν)

theorem gaussian_ac : P.map Y.initial ≪ Wick.reference M (wickScale a d ν) := by
  rw [field_reconstruction h]
  exact (modes_ac h ha hd hν).map (OU.assemble_meas _)

variable {γ : Measure (Little H (-1))}
    (hr : MeasurePreserving (coeff H (-1)) γ (Wick.reference M (wickScale a d ν)))
include hr

theorem marginal_ac : P.map (Y.field zero_lt_one 0) ≪ γ := by
  apply lift_ac (coeff_embedding H (-1))
  rw [hr.map_eq,Measure.map_map (coeff_embedding _ _).measurable (Y.measurable _ _)]
  exact gaussian_ac h ha hd hν

theorem wick_agreement (hc : χ ≠ 0) {U₀ V₀ : WickMap H}
    (hU : WickVersion γ (wickScale a d ν) 2 U₀)
    (hV : WickVersion γ (wickScale a d ν) 3 V₀) :
    U =ᵐ[P.map (Y.field zero_lt_one 0)] U₀ ∧ V =ᵐ[P.map (Y.field zero_lt_one 0)] V₀ := by
  have hu := marginal_ac h ha hd hν hr
  exact ⟨Kawasaki.wick_agreement hu (h.powers hc).1.1.prob hU.prob,
    Kawasaki.wick_agreement hu (h.powers hc).2.1.prob hV.prob⟩

end Kawasaki.Reversal
