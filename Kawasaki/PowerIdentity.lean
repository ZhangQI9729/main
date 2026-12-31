import Kawasaki.PowerMark

/-! The exact expected Taylor remainder, obtained by compensation. -/
open MeasureTheory Real Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F G : Marked Ω I}
    {a b C p : ℝ}

def remainderMark (p : ℝ) (U : ℝ → Ω → ℝ) (F : Marked Ω I) : Marked Ω I :=
  fun t w i => powerError p (U t w) (F t w i)

omit [Fintype I] in
theorem PredictableMark.sub {𝓕 : Filtration ℝ m}
    (hf : PredictableMark 𝓕 a F) (hg : PredictableMark 𝓕 a G) :
    PredictableMark 𝓕 a (fun t w i => F t w i - G t w i) := fun i => (hf i).sub (hg i)

omit [Fintype I] in
theorem LocalEnvelope.sub (he : LocalEnvelope μ a F) (hg : LocalEnvelope μ a G) :
    LocalEnvelope μ a (fun t w i => F t w i - G t w i) := by
  intro T hT i
  obtain ⟨H,hH,hf⟩ := he T hT i
  obtain ⟨K,hK,hu⟩ := hg T hT i
  exact ⟨_,hH.add hK,fun w t ht => (abs_sub _ _).trans (add_le_add (hf w t ht) (hu w t ht))⟩

namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)

theorem compensating_diff (hf : PredictableMark h.past a F) (hg : PredictableMark h.past a G)
    (he : MarkEnvelope μ a b F) (hu : MarkEnvelope μ a b G) (w : Ω) :
    J.compensating X label (fun t v i => F t v i - G t v i) a b w =
    J.compensating X label F a b w - J.compensating X label G a b w := by
  unfold compensating
  rw [← integral_sub (h.charge_integrable label hf he le_rfl w)
    (h.charge_integrable label hg hu le_rfl w)]
  simp only [charge,mul_sub,sum_sub_distrib]

variable [Nonempty S] [IsProbabilityMeasure μ]
    (hf : PredictableMark h.past a F) (hc : 0 ≤ C) (hb : MarkBound F C) (hr : ℓ.Runs a)
    (hab : a ≤ b) (hp : 2 ≤ p)
include hf hc hb hr hab hp

theorem power_identity :
    let M := h.compensated label F a
    let R := remainderMark p (h.leftComp label F a) F
    PredictableMark h.past a R ∧ LocalEnvelope μ a R ∧
    Integrable (J.compensating X label R a b) μ ∧
    (∫ w, |M b w|^p ∂μ) = ∫ w, J.compensating X label R a b w ∂μ := by
  let U := h.leftComp label F a
  let D := powerDiff p U F
  let L := powerLinear p U F
  let R := remainderMark p U F
  have hu := h.leftComp_pred label hf hb.localEnvelope hr
  have hd : PredictableMark h.past a D := powerDiff_pred hu hf p
  have hl : PredictableMark h.past a L := powerLinear_pred hu hf hp
  have he : LocalEnvelope μ a D := h.powerDiff_envelope label hc hb hp
  have hj : LocalEnvelope μ a L := h.powerLinear_envelope label hc hb hp
  obtain ⟨hi,hk,hc'⟩ := h.mark_compensation label hd (he b hab) le_rfl hr hab
  have hm := (h.mark_compensation label hl (hj b hab) le_rfl hr hab).2.1
  have heq : J.compensating X label R a b =
      fun w => J.compensating X label D a b w - J.compensating X label L a b w :=
    funext (h.compensating_diff label hd hl (he b hab) (hj b hab))
  refine ⟨hd.sub hl,he.sub hj,heq.symm ▸ hk.sub hm,?_⟩
  have hito (w : Ω) : |h.compensated label F a b w|^p =
      h.jumping label D a b w - J.compensating X label L a b w := by
    have ht := h.compensated_ito label hf hb.envelope hab (φ := fun x => |x|^p)
      (fun x => hasDerivAt_abs_rpow x (by linarith : 1 < p)) (powerSlope_cont hp) w
    rw [abs_zero,zero_rpow (by linarith : p ≠ 0),sub_zero] at ht
    exact ht
  change (∫ w, |h.compensated label F a b w|^p ∂μ) = ∫ w, J.compensating X label R a b w ∂μ
  simp_rw [hito,heq]
  rw [integral_sub hi hm,integral_sub hk hm,hc']

end Chain
end Kawasaki.JumpSystem

