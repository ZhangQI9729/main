import Kawasaki.SampleLaw
import Kawasaki.InitialProjection

/-! The actual forward trajectory with its evaluation σ-field. Different realizations and probability spaces are allowed. -/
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

def Chain.futureSample (h : Chain ℓ μ X) (w : Ω) : StepSample S :=
  ⟨fun t => forwardPath X t w,(h.regular w).forward⟩

omit [Nonempty S] [IsProbabilityMeasure μ] [MeasurableSingletonClass S] in
theorem Chain.futureSample_meas (h : Chain ℓ μ X) : Measurable h.futureSample :=
  (measurable_pi_lambda _ fun t => h.measurable (max 0 t)).subtype_mk

omit [Nonempty S] [IsProbabilityMeasure μ] [MeasurableSingletonClass S]
    [MeasurableSpace S] in
theorem Chain.futureSample_init (h : Chain ℓ μ X) :
    (fun w : StepSample S => w.val 0) ∘ h.futureSample = X 0 := forward_eq X le_rfl

theorem Chain.futureSample_law (h : Chain ℓ μ X) (g : Chain ℓ' ν Y)
    (hr : ℓ.Runs 0) (hr' : ℓ'.Runs 0) (he : μ.map (X 0) = ν.map (Y 0)) :
    μ.map h.futureSample = ν.map g.futureSample := by
  classical
  have h₁ := h.future hr _ (ℓ.nonneg 0) (ℓ.total 0) rfl
  have h₂ := g.future hr' _ (ℓ.nonneg 0) (ℓ.total 0) (h.same_initial g he).symm
  exact h₁.sample_law h₂

omit [IsProbabilityMeasure μ] in
theorem Chain.futureSample_tilt (h : Chain ℓ μ X) (g : Chain ℓ' ν Y)
    (hr : ℓ.Runs 0) (hr' : ℓ'.Runs 0) (hc : InitialChange μ η (X 0) π)
    (he : ν.map (Y 0) = π.toMeasure) : η.map h.futureSample = ν.map g.futureSample := by
  obtain ⟨l,hl,hz⟩ := h.change_initial hr hc
  have hi : η.map (forwardPath X 0) = ν.map (Y 0) := by rw [forward_eq X le_rfl,hc.init,he]
  have hpath : h.futureSample = hz.futureSample := by
    funext w
    apply Subtype.ext
    funext t
    exact congrFun (forward_eq X (le_max_left _ _)).symm w
  rw [hpath,hz.futureSample_law g hl hr' hi]

end Kawasaki.JumpSystem

