import Kawasaki.ConvolutionAllTimes
import Kawasaki.EnergyShiftedStarts

/-! The actual convolution is a linear reference with the scaled cylindrical noise. -/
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
open Energy Comparison
variable {Y : Ω → Fin 3 → C(Window T,Little H roughOrder)}
  {χ A σ : ℝ} {Q : Measure (Noise T)}

omit [IsProbabilityMeasure P] in
theorem TwoSided.ref (hb : TwoSided P B) (ht : 0 ≤ T)
    (h : LeftLimit P B a d ν X) (hz : ∀ t, ∀ᵐ w ∂P, Z w t = assemble M (X w t.val))
    (hy : ∀ᵐ w ∂P, ∀ t, coeff H roughOrder (Y w 0 t) = Z w t) :
    ∀ᵐ w ∂P, LinearReference ht H M ν (noisePath ht (scaled B a d) w) (viewPath (Y w 0)) := by
  filter_upwards [hy,h.simultaneous hb ht hz] with w hw he
  let U := extend ht (Y w 0)
  have hu (s) (hs : s ∈ Icc 0 T) : coeff H roughOrder (U s) =
      assemble M (fun i => drivenMode B a d ν X w i s) := by
    exact (congrArg (coeff H roughOrder) (at_window ht (Y w 0) ⟨s,hs⟩)).trans
      ((hw _).trans (he _))
  refine ⟨U,extend_cont ht _,fun s hs => ?_,fun _ => rfl,?_⟩
  · rw [hu s hs]; exact ⟨assemble_zero _ _,assemble_real _ _⟩
  intro i t
  have hi (s) (hs : s ∈ Icc 0 T) : Comparison.mode i (U s) = drivenMode B a d ν X w i s := by
    rw [Comparison.mode,hu s hs,read_assemble]
  have hv : ∫ r in (0:ℝ)..t.val, velocity ν 0 0 i (U r) ((0 : ℝ → Rough H) r) =
      -OU.damping ν 0 i * ∫ r in (0:ℝ)..t.val, drivenMode B a d ν X w i r := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.property.1] at hr
    dsimp only
    rw [velocity_mode,hi _ ((Icc_subset_Icc_right t.property.2) hr),OU.damping]
    ring
  have hm (j) : Continuous (DiagonalBracket.paths T (scaled B a d) w j) :=
    (hb.scaled_cont a d j w).comp continuous_subtype_val
  rw [noisePath,collectNoise_eval ht hm,obs,hv,hi _ t.property,
    hi 0 (left_mem_Icc.mpr ht)]
  exact (by simpa only [neg_mul,sub_neg_eq_add] using
    (hb.mode_eq a d ν X w i T t t.property).symm)

end Kawasaki.Convolution

