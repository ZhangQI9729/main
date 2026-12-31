import Kawasaki.FutureSample
import Kawasaki.PathBorel

/-! Raw spin configurations as states of the J₁ space, with a measurable restriction from all future times. -/
open MeasureTheory InformationTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω Λ : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ ℓ' : J.Schedule} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {μ η : Measure Ω} {ν : Measure Λ} {X : ℝ → Ω → S} {Y : ℝ → Λ → S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {π : ProbabilityMeasure S} {T : ℝ}
variable [MetricSpace S] [BorelSpace S]

def StepSample.segment (T : ℝ) (w : StepSample S) : DPath T S where
  val t := w.val t
  right t := by
    obtain ⟨r,hr,he⟩ := w.property.1 t
    have ht : Tendsto (fun s : Window T => (s:ℝ)) (𝓝[≥] t) (𝓝 (t:ℝ)) :=
      continuous_subtype_val.continuousWithinAt
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hr)] with s hs hs'
    exact he s hs hs'
  left t := by
    obtain ⟨r,hr,x,he⟩ := w.property.2 t
    have ht : Tendsto (fun s : Window T => (s:ℝ)) (𝓝[<] t) (𝓝 (t:ℝ)) :=
      continuous_subtype_val.continuousWithinAt
    refine ⟨x,tendsto_nhds_of_eventually_eq ?_⟩
    filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds hr)] with s hs hs'
    exact he s hs' hs
  bounded := Set.toFinite _ |>.isBounded

omit [Nonempty S] [MeasurableSingletonClass S] in
theorem StepSample.segment_meas (ht : 0 ≤ T) : Measurable (segment (S := S) T) := by
  apply (DPath.trace_embedding ht).measurable_comp_iff.mp
  refine measurable_pi_lambda _ fun q => ?_
  change Measurable fun w : StepSample S => w.val (DPath.clipRat ht q)
  exact (measurable_pi_apply _).comp measurable_subtype_coe

def Chain.spinWindow (h : Chain ℓ μ X) (T : ℝ) (w : Ω) : DPath T S :=
  StepSample.segment T (h.sample w)

omit [Nonempty S] [MeasurableSingletonClass S] [MeasurableSpace S]
    [IsProbabilityMeasure μ] [BorelSpace S] in
theorem Chain.spinWindow_eq (h : Chain ℓ μ X) :
    h.spinWindow T = StepSample.segment T ∘ h.futureSample := by
  funext w
  exact DPath.ext fun t => congrFun (forward_eq X t.property.1).symm w

omit [Nonempty S] [MeasurableSingletonClass S] [IsProbabilityMeasure μ] in
theorem Chain.spinWindow_meas (h : Chain ℓ μ X) (ht : 0 ≤ T) :
    Measurable (h.spinWindow T) :=
  (StepSample.segment_meas ht).comp h.sample_meas

end Kawasaki.JumpSystem

