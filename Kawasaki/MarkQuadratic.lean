import Kawasaki.MarkIto

/-! The square martingale correction, its predictable continuous
compensator, and the isometry. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F G : Marked Ω I} {a b C : ℝ} {𝓕 : Filtration ℝ m}

omit [Fintype I] in
theorem PredictableMark.add (hf : PredictableMark 𝓕 a F) (hg : PredictableMark 𝓕 a G) :
    PredictableMark 𝓕 a (fun t w i => F t w i + G t w i) := fun i => (hf i).add (hg i)

omit [Fintype I] in
theorem PredictableMark.square (hf : PredictableMark 𝓕 a F) :
    PredictableMark 𝓕 a (fun t w i => F t w i ^ 2) :=
  fun i => (hf i).comp (measurable_id.pow_const (2:ℕ))

omit [Fintype I] in
theorem MarkBound.square (hf : MarkBound F C) :
    MarkBound (fun t w i => F t w i ^ 2) (C^2) :=
  fun t w i => by simpa only [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf t w i) 2

omit [Fintype I] in
theorem LocalEnvelope.add (he : LocalEnvelope μ a F) (hg : LocalEnvelope μ a G) :
    LocalEnvelope μ a (fun t w i => F t w i + G t w i) := by
  intro T hT i
  obtain ⟨H,hH,hf⟩ := he T hT i
  obtain ⟨K,hK,hu⟩ := hg T hT i
  exact ⟨_,hH.add hK,fun w t ht => (abs_add_le _ _).trans (add_le_add (hf w t ht) (hu w t ht))⟩

namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)

theorem compensating_sum (hf : PredictableMark h.past a F) (hg : PredictableMark h.past a G)
    (he : MarkEnvelope μ a b F) (hu : MarkEnvelope μ a b G) (w : Ω) :
    J.compensating X label (fun t v i => F t v i + G t v i) a b w =
    J.compensating X label F a b w + J.compensating X label G a b w := by
  unfold compensating
  rw [← integral_add (h.charge_integrable label hf he le_rfl w)
    (h.charge_integrable label hg hu le_rfl w)]
  simp only [charge,mul_add,sum_add_distrib]

def quadratic (label : S → S → I) (F : Marked Ω I) (a b : ℝ) (w : Ω) :=
  h.compensated label F a b w ^ 2 -
    J.compensating X label (fun t v i => F t v i ^ 2) a b w

variable [Nonempty S] [IsProbabilityMeasure μ] (hf : PredictableMark h.past a F)
    (hc : 0 ≤ C) (hb : MarkBound F C) (hr : ℓ.Runs a)
include hf hc hb hr

theorem quadratic_martingale : Martingale (h.quadratic label F a) h.past μ := by
  let H : Marked Ω I := fun t w i => 2*h.leftComp label F a t w * F t w i
  let Q : Marked Ω I := fun t w i => F t w i ^ 2
  have hp : PredictableMark h.past a H := fun i =>
    ((Pred.const 2).mul (h.leftComp_pred label hf hb.localEnvelope hr)).mul (hf i)
  have he : LocalEnvelope μ a H := by
    intro T hT i
    refine ⟨_,(((h.budget_allLp C hT).integrable.const_mul 2).mul_const C),fun w t ht => ?_⟩
    simp only [H,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h.leftComp_bound label hc hb ⟨ht.1.le,ht.2⟩ w)
      (by norm_num)) (hb _ _ _) (abs_nonneg _) (mul_nonneg (by norm_num) (h.budget_nonneg hc hT w))
  let V : Marked Ω I := fun t w i => H t w i + Q t w i
  have hv : h.quadratic label F a = h.compensated label V a := by
    funext t w
    rcases le_total a t with ht|ht
    · have hi := h.compensated_ito label hf hb.envelope ht
        (φ := fun x => x^2) (dφ := fun x => 2*x)
        (fun x => by simpa using (hasDerivAt_pow 2 x)) (by fun_prop) w
      have hj : (fun r v i => (h.leftComp label F a r v + F r v i)^2 - h.leftComp label F a r v^2) = V := by
        funext r v i; unfold V H Q; ring
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,hj] at hi
      rw [quadratic,hi,compensated]
      have hg := h.compensating_sum label hp hf.square (he t ht) hb.square.envelope w
      change J.compensating X label V a t w = _ at hg
      rw [hg]
      exact (sub_sub _ _ _)
    simp [quadratic,h.compensated_before label F ht,h.compensated_before label V ht,
      compensating_before J X label _ ht]
  rw [hv]
  exact h.compensated_martingale label (hp.add hf.square) (he.add hb.square.localEnvelope) hr

theorem mark_isometry (b : ℝ) :
    (∫ w, h.compensated label F a b w ^ 2 ∂μ) =
    ∫ w, J.compensating X label (fun t v i => F t v i ^ 2) a b w ∂μ := by
  rcases le_total a b with ht|ht
  · have hm := h.quadratic_martingale label hf hc hb hr
    have hz := hm.setIntegral_eq ht MeasurableSet.univ
    have hi := (h.compensated_allLp label hc hb hf hr ht).norm_rpow (by norm_num : (0:ℝ) ≤ 2)
    simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at hi
    have hj := (h.mark_compensation label hf.square hb.square.envelope le_rfl hr ht).2.1
    rw [setIntegral_univ,setIntegral_univ] at hz
    unfold quadratic at hz
    simp only [h.compensated_before label F (le_refl a),Pi.zero_apply,compensating_before J X label _ (le_refl a),
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,integral_zero] at hz
    rw [integral_sub hi hj] at hz
    exact sub_eq_zero.mp (by first | exact hz | exact hz.symm)
  simp [h.compensated_before label F ht,compensating_before J X label _ ht]

end Chain
end Kawasaki.JumpSystem

