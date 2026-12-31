import Kawasaki.ConvolutionForced

/-! Matching the continuous version at all times and in all Fourier coordinates. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode JumpSystem
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν} {B : RealMode → ℝ → Ω → ℝ}
  {ρ : Plane → ℝ} {H : Cutoff ρ} {X : Ω → ℝ → RealMode → ℝ}
  {Z : Ω → C(Window T,Spectrum)}
open TopologicalSpace

omit [IsProbabilityMeasure P] in
theorem LeftLimit.simultaneous (h : LeftLimit P B a d ν X) (hb : TwoSided P B)
    (ht : 0 ≤ T) (hz : ∀ t, ∀ᵐ w ∂P, Z w t = assemble M (X w t.val)) :
    ∀ᵐ w ∂P, ∀ t, Z w t = assemble M (fun i => drivenMode B a d ν X w i t.val) := by
  haveI : Nonempty (Window T) := ⟨⟨0,le_rfl,ht⟩⟩
  have hh (t : Window T) : ∀ᵐ w ∂P, Z w t =
      assemble M (fun i => drivenMode B a d ν X w i t.val) := by
    filter_upwards [hz t,ae_all_iff.mpr (h.forced hb t.property.1)] with w hw he
    rw [hw,show (fun i => drivenMode B a d ν X w i t.val) = X w t.val from funext he]
  filter_upwards [ae_all_iff.mpr (fun n => hh (denseSeq (Window T) n))] with w hw
  have hc : Continuous (fun t : Window T => assemble M
      (fun i => drivenMode B a d ν X w i t.val)) :=
    assemble_cont.comp (continuous_const.prodMk (continuous_pi fun i =>
      (hb.cont_mode a d ν X w i).comp continuous_subtype_val))
  exact congrFun ((denseRange_denseSeq _).equalizer (Z w).continuous hc (funext hw))

end Kawasaki.Convolution

