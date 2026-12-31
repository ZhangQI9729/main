import Kawasaki.ConvolutionContinuation

/-! Transfer of the time increments and reference law to the original Brownian sample space. -/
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
theorem spectrum_law (ha : 0 < a) (hd : 0 < d) (M t : ℝ) :
    MeasurePreserving (fun w => assemble M (X w t)) P (Wick.reference M (wickScale a d ν)) :=
  (MeasurePreserving.mk (OU.assemble_meas M) rfl).comp (h.marginal ha hd t)

omit [IsProbabilityMeasure P] in
theorem marginals (ha : 0 < a) (hd : 0 < d) (hm : StronglyMeasurable Z)
    (hz : ∀ t, ∀ᵐ w ∂P, Z w t = assemble M (X w t.val)) :
    Wick.Marginals P Z M (wickScale a d ν) := by
  intro t
  exact ⟨((continuous_eval_const t).comp_stronglyMeasurable hm).measurable,
    (Measure.map_congr (hz t)).trans (h.spectrum_law ha hd M _).map_eq⟩

omit [IsProbabilityMeasure P] in
theorem increments (ha : 0 < a) (hd : 0 < d) (hT : 0 < T)
    (hz : ∀ t, ∀ᵐ w ∂P, Z w t = assemble M (X w t.val)) : Wick.ModeIncrements P Z := by
  obtain ⟨Y,hy⟩ := realize η ha hd hν M hT
  intro p hp
  obtain ⟨C,hC,hb⟩ := hy.increments ha hd p hp
  refine ⟨C,hC,fun n k hk s t hst => ?_⟩
  let f (x : ℝ → RealMode → ℝ) :=
    ‖assemble M (x t.val) k - assemble M (x s.val) k‖^(2*p)
  have hm (r : ℝ) : Measurable (fun x : ℝ → RealMode → ℝ => assemble M (x r) k) :=
    (measurable_pi_apply k).comp ((OU.assemble_meas M).comp (measurable_pi_apply r))
  have hf : Measurable f := ((hm _).sub (hm _)).norm.pow_const _
  refine le_trans (le_of_eq (Eq.trans ?_ ((h.observe f hf).trans ?_))) (hb n k hk s t hst)
  · apply integral_congr_ae
    filter_upwards [hz t,hz s] with w ht hs
    rw [ht,hs]
  · apply integral_congr_ae
    filter_upwards [hy.at_time t,hy.at_time s] with w ht hs
    rw [ht,hs]

end JointLaw

end Kawasaki.Convolution

