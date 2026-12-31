import Kawasaki.ExponentialMark

/-! Exact stochastic exponential, with moment control from the jump
count instead of localization. -/
open MeasureTheory Real Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem.Chain
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F : Marked Ω I}
    {a b C θ : ℝ}
    (h : Chain ℓ μ X) (label : S → S → I)

theorem exponential_pos (F : Marked Ω I) (θ a t : ℝ) (w : Ω) :
    0 < h.exponential label F θ a t w := exp_pos _

theorem exponential_before (F : Marked Ω I) (θ : ℝ) (hba : b ≤ a) (w : Ω) :
    h.exponential label F θ a b w = 1 := by
  rw [exponential,h.jumping_before _ _ hba,compensating_before _ _ _ _ hba,sub_self,exp_zero]

variable (hf : PredictableMark h.past a F) (hb : MarkBound F C)
include hf hb

theorem exponential_integral [IsFiniteMeasure μ] (θ : ℝ) :
    h.exponential label F θ a = (fun _ _ => (1:ℝ)) +
      h.compensated label (h.expIntegrand label F θ a) a := by
  funext t w
  rw [Pi.add_apply,Pi.add_apply]
  rcases le_total a t with ht|ht
  · have hi := h.mark_ito label (scaledMark θ F) (hf.exponential θ)
      (hb.exponential θ).envelope ht hasDerivAt_exp continuous_exp w
    have he : h.exponential label F θ a t w - 1 =
        h.compensated label (h.expIntegrand label F θ a) a t w := by
      rw [exp_zero] at hi
      refine hi.trans (congrArg₂ (· - ·) ?_ ?_)
      · apply sum_congr rfl
        intro r _
        simp only [exp_add,expIntegrand,expLeft,expMark,scaledMark,mul_sub,mul_one]
      · apply setIntegral_congr_fun measurableSet_Ioc
        intro r _
        simp only [charge,mul_sum,expIntegrand,expLeft]
        exact sum_congr rfl fun _ _ => by ring
    exact sub_eq_iff_eq_add'.mp he
  rw [h.exponential_before _ _ _ ht,h.compensated_before _ _ ht,Pi.zero_apply,add_zero]

variable [IsProbabilityMeasure μ] [Nonempty S] (hr : ℓ.Runs a)
include hr

theorem exponential_martingale (θ : ℝ) :
    Martingale (h.exponential label F θ a) h.past μ := by
  rw [h.exponential_integral label hf hb]
  exact (martingale_const _ _ _).add (h.compensated_martingale _
    (h.expIntegrand_pred _ hf hb hr _) (h.expIntegrand_envelope _ hb _) hr)

theorem exponential_mean (θ : ℝ) (hab : a ≤ b) :
    (∫ w, h.exponential label F θ a b w ∂μ) = 1 := by
  have he := (h.exponential_martingale label hf hb hr θ).setIntegral_eq hab MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ] at he
  simp only [h.exponential_before label F θ (le_refl a),integral_const,probReal_univ,one_smul] at he
  exact he.symm

end Kawasaki.JumpSystem.Chain

