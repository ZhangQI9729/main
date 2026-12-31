import Kawasaki.ConvolutionObservable

/-! Equality of the full convolution law after transfer to any two-sided Brownian motion. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {f g : ℝ → ℝ} {u v : ℝ}
variable {B : RealMode → ℝ → Ω → ℝ} {ι : Type} [Fintype ι]
variable {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {B' : RealMode → ℝ → Ω' → ℝ} {n : ℕ}
open JumpSystem
open Finset hiding Ioc Icc Ioo Iic Ioi
variable {l m : ℕ}
variable {F : ℝ → Sample → RealMode → ℝ}

def field (F : ℝ → Sample → RealMode → ℝ) (B : RealMode → ℝ → Ω → ℝ)
    (w : Ω) (t : ℝ) := F t (record B w)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem Representation.field_meas (h : Representation ξ a d hν B F) (h' : TwoSided Q B') :
    Measurable (field F B') :=
  measurable_pi_lambda _ fun t => (h.measurable t).comp h'.record_meas

omit [IsProbabilityMeasure P] in
theorem process_meas (ξ : Isonormal P SpaceTime) (a d : ℝ) (hν : 0 < ν) :
    Measurable (fun w t => process ξ a d hν t w) :=
  measurable_pi_lambda _ fun _ => array_meas ξ _

theorem Representation.law (h : Representation ξ a d hν B F) (hb : TwoSided P B)
    (h' : TwoSided Q B') :
    Q.map (field F B') = P.map (fun w t => process ξ a d hν t w) := by
  have he : Q.map (field F B') = P.map (field F B) := by
    let G (x : Sample) (t : ℝ) := F t x
    have hm : Measurable G := measurable_pi_lambda _ (h.measurable)
    have hh := congrArg (Measure.map G) (h'.law hb)
    rw [Measure.map_map hm h'.record_meas,Measure.map_map hm hb.record_meas] at hh
    exact hh
  rw [he]
  apply pi_law_ext
  intro S
  rw [Measure.map_map S.measurable_restrict (h.field_meas hb),
    Measure.map_map S.measurable_restrict (process_meas ξ a d hν)]
  apply Measure.map_congr
  filter_upwards [ae_all_iff.mpr (fun t : S => h.represents t.val)] with w hw
  exact funext hw

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem TwoSided.transfer (hb : TwoSided P B)
    [IsProbabilityMeasure Q] (h' : TwoSided Q B') (f : Sample → ℝ) (hf : Measurable f) :
    (∫ w, f (record B' w) ∂Q) = ∫ w, f (record B w) ∂P := by
  rw [← integral_map h'.record_meas.aemeasurable hf.aestronglyMeasurable,h'.law hb,
    integral_map hb.record_meas.aemeasurable hf.aestronglyMeasurable]

end Kawasaki.Convolution

