import Kawasaki.ConvolutionTransfer

/-! Trace, finite-interval coefficients and Wick paths on the original probability space. -/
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
namespace JointLaw
variable (h : JointLaw P X η a d hν)
include h

omit [IsProbabilityMeasure P] in
theorem spatial (ha : 0 < a) (hd : 0 < d) (H : Cutoff ρ) (hs : 0 < s) :
    ∃ Y, Spatial P X s Y := by
  refine spatial_of_law (D := wickScale a d ν) (by unfold wickScale; positivity) ?_ H hs
  intro t
  simpa only [Complex.ofReal_zero] using h.spectrum_law ha hd 0 t

omit [IsProbabilityMeasure P] in
theorem variance (ha : 0 < a) (hd : 0 < d) (t : ℝ) (k : Frequency) :
    (∫ w, ‖assemble 0 (X w t) k‖^2 ∂P) = freeVariance (wickScale a d ν) k := by
  have hm : Measurable (fun x : ℝ → RealMode → ℝ => assemble 0 (x t) k) := by
    have hm' : Measurable (assemble 0) := by simpa only [Complex.ofReal_zero] using OU.assemble_meas 0
    exact (measurable_pi_apply k).comp (hm'.comp (measurable_pi_apply t))
  exact (h.observe (fun x => ‖assemble 0 (x t) k‖^2) (hm.norm.pow_const _)).trans
    (Convolution.variance η ha hd hν _ _)

theorem trace (ha : 0 < a) (hd : 0 < d) {Y : ℝ → Ω → FourierL2}
    (hy : Spatial P X s Y) (t : ℝ) :
    HasSum (fun k => (1+omega k)^(-s)*freeVariance (wickScale a d ν) k)
      (∫ w, ‖Y t w‖^2 ∂P) := by
  apply hy.trace_of_modes
  intro k
  rw [← h.variance ha hd t,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hy.modes t] with w hw
  rw [hw,sobScaled_sq]
  rfl

theorem limits (ha : 0 < a) (hd : 0 < d) (hT : 0 < T)
    (hz : ∀ t, ∀ᵐ w ∂P, Z w t = assemble M (X w t.val)) (hm : StronglyMeasurable Z)
    (H : Cutoff ρ) (hs : 0 < s) (hs' : s < 1) :
    ∃ Y, Limits P H s M (wickScale a d ν) Z Y :=
  Convolution.limits hm (h.marginals ha hd hm hz) (h.increments ha hd hT hz)
    (by unfold wickScale; positivity) hT H hs hs'

end JointLaw

omit [IsProbabilityMeasure P] in
theorem Spatial.interval_modes {Y : ℝ → Ω → FourierL2} (h : Spatial P X s Y)
    (hν : 0 < ν) (hut : u ≤ t) :
    ∀ᵐ w ∂P, (finiteField hν Y u t w : Spectrum) =
      sobScaled (-s) (assemble 0 (fun i => interval X ν i u t w)) := by
  filter_upwards [h.modes t,h.modes u] with w ht hu
  funext k
  change Y t w k - (attenuation ν (t-u) k:ℂ)*Y u w k = _
  have he (i) : interval X ν i u t w =
      X w t i - exp (-(OU.damping ν 0 i*(t-u))) * X w u i := rfl
  rw [ht,hu,sobScaled,sobScaled,sobScaled,assemble_change hut he]
  ring

end Kawasaki.Convolution

