import Kawasaki.MarkQuadratic
import Kawasaki.PowerTaylor

/-! Integrable envelopes for the full jump increment of |M|^p
and for its first-order term. -/
open MeasureTheory Real Filter Finset
noncomputable section
namespace Kawasaki
variable {p : ℝ}

theorem powerSlope_abs (hp : 2 ≤ p) (x : ℝ) :
    |powerSlope p x| = p*|x|^(p-1) := by
  have h0 : 0 ≤ p := by linarith
  rw [powerSlope,abs_mul,abs_of_nonneg (by positivity : 0 ≤ p * |x|^(p-2)),mul_assoc,
    rpow_step (abs_nonneg x) (by linarith : 0 < p-1),show p-1-1 = p-2 by ring]
  ring

namespace JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F : Marked Ω I}
    {a b C : ℝ}

def powerDiff (p : ℝ) (U : ℝ → Ω → ℝ) (F : Marked Ω I) : Marked Ω I :=
  fun t w i => |U t w + F t w i|^p - |U t w|^p

def powerLinear (p : ℝ) (U : ℝ → Ω → ℝ) (F : Marked Ω I) : Marked Ω I :=
  fun t w i => powerSlope p (U t w) * F t w i

omit [Fintype I] in
theorem powerDiff_pred {𝓕 : Filtration ℝ m} {U : ℝ → Ω → ℝ}
    (hu : Pred 𝓕 a U) (hf : PredictableMark 𝓕 a F) (p : ℝ) :
    PredictableMark 𝓕 a (powerDiff p U F) :=
  fun i => ((hu.add (hf i)).comp (continuous_id.abs.measurable.pow_const p)).sub
    (hu.comp (continuous_id.abs.measurable.pow_const p))

omit [Fintype I] in
theorem powerLinear_pred {𝓕 : Filtration ℝ m} {U : ℝ → Ω → ℝ}
    (hu : Pred 𝓕 a U) (hf : PredictableMark 𝓕 a F) (hp : 2 ≤ p) :
    PredictableMark 𝓕 a (powerLinear p U F) :=
  fun i => (hu.comp (powerSlope_cont hp).measurable).mul (hf i)

namespace Chain
variable [Nonempty S] [IsProbabilityMeasure μ] (h : Chain ℓ μ X) (label : S → S → I)
    (hc : 0 ≤ C) (hf : MarkBound F C) (hp : 2 ≤ p)
include hc hf hp

theorem powerDiff_envelope : LocalEnvelope μ a (powerDiff p (h.leftComp label F a) F) := by
  intro T hT i
  have h0 : 0 ≤ p := by linarith
  have hi := h.budget_allLp C hT
  refine ⟨_,(((hi.add (AllLp.const C)).norm_rpow h0).add (hi.norm_rpow h0)),fun w t ht => ?_⟩
  have he := h.leftComp_bound label hc hf (t := t) ⟨ht.1.le,ht.2⟩ w
  have hn := h.budget_nonneg hc hT w
  simp only [powerDiff,norm_eq_abs,Pi.add_apply,abs_of_nonneg hn,abs_of_nonneg (add_nonneg hn hc)]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
  exact add_le_add (rpow_le_rpow (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add he (hf _ _ _))) h0)
    (rpow_le_rpow (abs_nonneg _) he h0)

theorem powerLinear_envelope : LocalEnvelope μ a (powerLinear p (h.leftComp label F a) F) := by
  intro T hT i
  have h0 : 0 ≤ p-1 := by linarith
  have hi := (h.budget_allLp C hT).norm_rpow h0
  refine ⟨_,((hi.const_mul p).mul_const C),fun w t ht => ?_⟩
  have he := h.leftComp_bound label hc hf (t := t) ⟨ht.1.le,ht.2⟩ w
  have hn := h.budget_nonneg hc hT w
  simp only [powerLinear,abs_mul,powerSlope_abs hp,norm_eq_abs,abs_of_nonneg hn]
  have h1 : 0 ≤ p := by linarith
  exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) he h0) h1)
    (hf _ _ _) (abs_nonneg _) (by positivity)

end Chain
end JumpSystem
end Kawasaki

