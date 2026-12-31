import Kawasaki.AuxVariationRate

/-! Exponential change of variables for a bounded marked integrand. -/
open MeasureTheory Real Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F : Marked Ω I}
    {a b C θ : ℝ} {𝓕 : Filtration ℝ m}

def scaledMark (θ : ℝ) (F : Marked Ω I) : Marked Ω I := fun t w i => θ * F t w i
def expMark (θ : ℝ) (F : Marked Ω I) : Marked Ω I := fun t w i => exp (θ * F t w i) - 1

omit [Fintype I] in
theorem PredictableMark.scaled (hf : PredictableMark 𝓕 a F) (θ : ℝ) :
    PredictableMark 𝓕 a (scaledMark θ F) := fun i => (Pred.const θ).mul (hf i)

omit [Fintype I] in
theorem PredictableMark.exponential (hf : PredictableMark 𝓕 a F) (θ : ℝ) :
    PredictableMark 𝓕 a (expMark θ F) := fun i =>
  (((hf.scaled θ) i).comp measurable_exp).sub (Pred.const 1)

omit [Fintype I] in
theorem MarkBound.scaled (hf : MarkBound F C) (θ : ℝ) :
    MarkBound (scaledMark θ F) (|θ| * C) := by
  intro t w i
  rw [scaledMark,abs_mul]; exact mul_le_mul_of_nonneg_left (hf t w i) (abs_nonneg _)

omit [Fintype I] in
theorem MarkBound.exponential (hf : MarkBound F C) (θ : ℝ) :
    MarkBound (expMark θ F) (exp (|θ| * C)+1) := by
  intro t w i
  apply (abs_sub _ _).trans
  rw [abs_one,abs_of_pos (exp_pos _)]
  exact add_le_add (exp_le_exp.mpr ((le_abs_self _).trans (hf.scaled θ t w i))) le_rfl

namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)

def exponential (label : S → S → I) (F : Marked Ω I) (θ a t : ℝ) (w : Ω) :=
  exp (h.jumping label (scaledMark θ F) a t w - J.compensating X label (expMark θ F) a t w)

def expLeft (label : S → S → I) (F : Marked Ω I) (θ a t : ℝ) (w : Ω) :=
  exp (h.leftJumps label (scaledMark θ F) a t w - J.compensating X label (expMark θ F) a t w)

def expIntegrand (label : S → S → I) (F : Marked Ω I) (θ a : ℝ) : Marked Ω I :=
  fun t w i => h.expLeft label F θ a t w * expMark θ F t w i

variable [Nonempty S] [IsProbabilityMeasure μ]
    (hf : PredictableMark h.past a F) (hb : MarkBound F C) (hr : ℓ.Runs a)
include hf hb hr

theorem leftJumps_pred : Pred h.past a (h.leftJumps label F a) := by
  have he := (h.leftComp_pred label hf hb.localEnvelope hr).add
    (h.compensating_pred label hf hb.localEnvelope hr)
  simpa only [leftComp,sub_add_cancel] using he

theorem expIntegrand_pred (θ : ℝ) : PredictableMark h.past a (h.expIntegrand label F θ a) := by
  have hp := h.leftJumps_pred label (hf.scaled θ) (hb.scaled θ) hr
  have hm := h.compensating_pred label (hf.exponential θ) (hb.exponential θ).localEnvelope hr
  exact fun i => ((hp.sub hm).comp measurable_exp).mul ((hf.exponential θ) i)

omit hf hr in
theorem expIntegrand_envelope (θ : ℝ) :
    LocalEnvelope μ a (h.expIntegrand label F θ a) := by
  intro T hT i
  let K := exp (|θ| * C)+1
  let L := max (|θ| * C) K
  have hk : 0 ≤ K := by unfold K; positivity
  have hl : 0 ≤ L := hk.trans (le_max_right _ _)
  have hf' : MarkBound (expMark θ F) L :=
    fun r w j => (hb.exponential θ r w j).trans (le_max_right _ _)
  refine ⟨_,(h.budget_exp hl hT).mul_const K,fun w t ht => ?_⟩
  simp only [expIntegrand,expLeft,abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_mul _ (hb.exponential θ t w i) (abs_nonneg _) (exp_pos _).le
  rw [exp_le_exp]
  apply (le_abs_self _).trans
  apply (abs_sub _ _).trans
  apply add_le_add _ (compensating_bound J X label hl hf' ⟨ht.1.le,ht.2⟩ w)
  rw [← h.jumpSum_const]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum fun _ _ => (hb.scaled θ _ _ _).trans (le_max_left _ K)).trans
    (sum_le_sum_of_subset_of_nonneg
      (Subset.trans (filter_subset _ _) ((h.regular w).jumps_subset le_rfl ht.2)) (fun _ _ _ => hl))

end Chain
end Kawasaki.JumpSystem

