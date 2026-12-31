import Kawasaki.FDDLimit

/-! Equality of translated and reversed continuous path laws follows
from full joint laws at finite sets of times. -/
open MeasureTheory Filter TopologicalSpace
noncomputable section
namespace Kawasaki
variable {E Ω : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℝ → Ω → E}

def JointInvariant (P : Measure Ω) (Y : ℝ → Ω → E) (g : ℝ → ℝ) :=
  ∀ (ι : Type) [Fintype ι] (t : ι → ℝ), (∀ i, 0 ≤ t i) → (∀ i, 0 ≤ g (t i)) →
    P.map (fun w i => Y (t i) w) = P.map (fun w i => Y (g (t i)) w)

structure ReversibleLaw (P : Measure Ω) (Y : ℝ → Ω → E) : Prop where
  meas : ∀ t, 0 ≤ t → Measurable (Y t)
  shift : ∀ d : ℝ, 0 ≤ d → JointInvariant P Y (fun t => d+t)
  reverse : ∀ T : ℝ, 0 ≤ T → JointInvariant P Y (fun t => T-t)

omit [MetricSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
  [IsProbabilityMeasure P] in
theorem ReversibleLaw.marginal (h : ReversibleLaw P Y) (t : ℝ) (ht : 0 ≤ t) :
    P.map (Y t) = P.map (Y 0) := by
  have he := h.shift t ht Unit (fun _ => 0) (fun _ => le_rfl)
    (fun _ => by simpa using ht)
  simp only [add_zero] at he
  have hg := congrArg (Measure.map (fun u : Unit → E => u ())) he
  rw [Measure.map_map (measurable_pi_apply _) (measurable_pi_lambda _ fun _ => h.meas _ le_rfl),
    Measure.map_map (measurable_pi_apply _) (measurable_pi_lambda _ fun _ => h.meas _ ht)] at hg
  exact hg.symm

section Windows
variable {T : ℝ}

def windowPath (Y : ℝ → Ω → E) (hc : ∀ w, ContinuousOn (fun t => Y t w) (Set.Ici 0))
    (g : ℝ → ℝ) (hg : Continuous g) (hp : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t)
    (w : Ω) : C(Set.Icc 0 T,E) :=
  ⟨fun r => Y (g r) w,(hc w).comp_continuous (hg.comp continuous_subtype_val)
    (fun r => hp r r.property)⟩

variable [MeasurableSpace C(Set.Icc 0 T,E)] [BorelSpace C(Set.Icc 0 T,E)]

theorem window_embedding (hT : 0 ≤ T) :
    ∃ d : ℕ → Set.Icc 0 T, MeasurableEmbedding (fun y : C(Set.Icc 0 T,E) => fun i => y (d i)) := by
  haveI : Nonempty (Set.Icc 0 T) := ⟨⟨0,le_rfl,hT⟩⟩
  refine ⟨denseSeq _,coordinate_embedding (fun i => (continuous_eval_const _).measurable) ?_⟩
  intro x y he
  exact DFunLike.coe_injective ((denseRange_denseSeq _).equalizer x.continuous y.continuous he)

theorem JointInvariant.path (hT : 0 ≤ T)
    (hY : ∀ t, 0 ≤ t → Measurable (Y t))
    (hc : ∀ w, ContinuousOn (fun t => Y t w) (Set.Ici 0))
    {g : ℝ → ℝ} (hg : Continuous g) (hp : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t)
    (h : JointInvariant P Y g) :
    P.map (windowPath Y hc id continuous_id (T := T) (fun _ hr => hr.1)) =
      P.map (windowPath Y hc g hg hp) := by
  obtain ⟨d,hd⟩ := window_embedding (E := E) hT
  have hm (f : ℝ → ℝ) (hf : Continuous f) (hu : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t) :
      Measurable (windowPath Y hc f hf hu) :=
    hd.measurable_comp_iff.mp (measurable_pi_lambda _ fun i => hY _ (hu _ (d i).property))
  apply coordinate_law (c := fun y : C(Set.Icc 0 T,E) => fun i => y (d i))
    (fun i => (continuous_eval_const _).measurable) hd.injective
  intro S
  have he : Measurable (fun x : C(Set.Icc 0 T,E) => S.restrict fun i => x (d i)) :=
    measurable_pi_lambda _ fun i => (continuous_eval_const (d i)).measurable
  rw [Measure.map_map he (hm _ _ _),Measure.map_map he (hm _ _ _)]
  exact h S (fun i => d i) (fun i => (d i).property.1) (fun i => hp _ (d i).property)

end Windows
end Kawasaki
