import Kawasaki.ConvolutionMeanSquare

/-! A convolution defined on the original Brownian probability space, with all its joint distributions identified. -/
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
variable {X : Ω → ℝ → RealMode → ℝ}
variable {η : Isonormal Q SpaceTime} {ρ : Plane → ℝ} {H : Cutoff ρ}
  {Z : Ω → C(Window T,Spectrum)}
open scoped ComplexConjugate

structure JointLaw (P : Measure Ω) (X : Ω → ℝ → RealMode → ℝ)
    (η : Isonormal Q SpaceTime) (a d : ℝ) (hν : 0 < ν) : Prop where
  measurable : Measurable X
  law : P.map X = Q.map (fun w t => process η a d hν t w)

theorem TwoSided.construct (h : TwoSided P B) (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) :
    ∃ (S : Set SpaceTime) (η : Isonormal (NormalCoordinates.law S) SpaceTime)
      (X : Ω → ℝ → RealMode → ℝ), JointLaw P X η a d hν ∧ LeftLimit P B a d ν X := by
  obtain ⟨S,⟨η⟩⟩ := NormalCoordinates.exists_isonormal SpaceTime
  obtain ⟨B',hb,hξ⟩ := cylindrical η ha hd
  obtain ⟨F,hf⟩ := hξ.representation ha hd hν
  exact ⟨S,η,field F B,⟨hf.field_meas h,hf.law hb h⟩,hf.ito hb hξ ha hd h⟩

namespace JointLaw
variable (h : JointLaw P X η a d hν)
include h

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem observe (g : (ℝ → RealMode → ℝ) → ℝ) (hg : Measurable g) :
    (∫ w, g (X w) ∂P) = ∫ w, g (fun t => process η a d hν t w) ∂Q := by
  rw [← integral_map h.measurable.aemeasurable hg.aestronglyMeasurable,h.law,
    integral_map (process_meas η a d hν).aemeasurable hg.aestronglyMeasurable]

omit [IsProbabilityMeasure P] in
theorem marginal (ha : 0 < a) (hd : 0 < d) (t : ℝ) :
    MeasurePreserving (fun w => X w t) P (Quadratic.product (weight (wickScale a d ν))) := by
  refine ⟨(measurable_pi_apply t).comp h.measurable,?_⟩
  change P.map ((fun f : ℝ → RealMode → ℝ => f t) ∘ X) = _
  rw [← Measure.map_map (measurable_pi_apply t) h.measurable,h.law,
    Measure.map_map (measurable_pi_apply t) (process_meas η a d hν)]
  exact (Convolution.marginal η ha hd hν t).map_eq

omit [IsProbabilityMeasure P] in
theorem stationary (ha : 0 < a) (hd : 0 < d) (r : ℝ) :
    P.map X = P.map (fun w t => X w (r+t)) := by
  let g (x : ℝ → RealMode → ℝ) (t : ℝ) := x (r+t)
  have hg : Measurable g := measurable_pi_lambda _ fun t => measurable_pi_apply _
  change _ = P.map (g ∘ X)
  rw [← Measure.map_map hg h.measurable,h.law,
    Measure.map_map hg (process_meas η a d hν)]
  exact Convolution.stationary η ha hd hν r

end JointLaw

end Kawasaki.Convolution

