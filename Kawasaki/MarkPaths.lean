import Kawasaki.MarkMartingale
import Kawasaki.JumpLimits

/-! Right continuity and left limits, and predictability of the
left limit and the continuous compensator. -/
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki.JumpSystem
variable {a : ℝ}

theorem continuous_Ioc_primitive {g : ℝ → ℝ} (hi : ∀ b, a ≤ b → IntegrableOn g (Set.Ioc a b)) :
    Continuous (fun t => ∫ r in Set.Ioc a t, g r) := by
  let f := (Set.Ioi a).indicator g
  have hf (s t : ℝ) : IntervalIntegrable f volume s t := by
    rw [intervalIntegrable_iff,IntegrableOn,integrable_indicator_iff measurableSet_Ioi,
      IntegrableOn,Measure.restrict_restrict measurableSet_Ioi]
    rw [Set.inter_comm,Set.uIoc,Set.Ioc_inter_Ioi]
    exact (hi (max a (max s t)) (le_max_left _ _)).mono_set
      (Set.Ioc_subset_Ioc (le_max_right _ _) (le_max_right _ _))
  have he (t : ℝ) : (∫ r in a..t, f r) = ∫ r in Set.Ioc a t, g r := by
    rcases le_total a t with hat|hat
    · rw [intervalIntegral.integral_of_le hat,setIntegral_indicator measurableSet_Ioi,Set.Ioc_inter_Ioi,max_self]
    rw [intervalIntegral.integral_of_ge hat,setIntegral_indicator measurableSet_Ioi,Set.Ioc_inter_Ioi,
      max_eq_right hat,Set.Ioc_self,Set.Ioc_eq_empty_of_le hat]
    simp
  rw [← funext he]
  exact intervalIntegral.continuous_primitive hf a

namespace Chain
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F : Marked Ω I}
    (h : Chain ℓ μ X) (label : S → S → I)

def leftJumps (label : S → S → I) (F : Marked Ω I) (a t : ℝ) (w : Ω) :=
  (h.regular w).beforeSum a t (fun r => F r w (label (h.leftState r w) (X r w)))

def leftComp (label : S → S → I) (F : Marked Ω I) (a t : ℝ) (w : Ω) :=
  h.leftJumps label F a t w - J.compensating X label F a t w

theorem comp_jump (F : Marked Ω I) (a t : ℝ) (w : Ω) :
    h.compensated label F a t w - h.leftComp label F a t w =
    if t ∈ (h.regular w).jumps a t then F t w (label (h.leftState t w) (X t w)) else 0 := by
  rw [compensated,leftComp,sub_sub_sub_cancel_right,jumping,(h.regular w).sum_before]
  exact add_sub_cancel_left _ _

variable (hf : PredictableMark h.past a F) (he : LocalEnvelope μ a F)
include hf he

theorem compensating_cont (w : Ω) : Continuous (fun t => J.compensating X label F a t w) :=
  continuous_Ioc_primitive fun _ hb => h.charge_integrable label hf (he _ hb) le_rfl w

theorem compensated_right (t : ℝ) (w : Ω) :
    ContinuousWithinAt (fun r => h.compensated label F a r w) (Set.Ici t) t := by
  obtain ⟨u,hu,hs⟩ := (h.regular w).right_sum a t
    (fun r => F r w (label (h.leftState r w) (X r w)))
  have hm : ContinuousWithinAt (fun r => h.jumping label F a r w) (Set.Ici t) t := by
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
    filter_upwards [Ico_mem_nhdsGE hu] with r hr
    exact hs r hr.1 hr.2
  exact hm.sub (h.compensating_cont label hf he w).continuousWithinAt

theorem compensated_left (t : ℝ) (w : Ω) :
    Tendsto (fun r => h.compensated label F a r w) (𝓝[<] t) (𝓝 (h.leftComp label F a t w)) := by
  obtain ⟨v,hv,hs⟩ := (h.regular w).left_sum a t
    (fun r => F r w (label (h.leftState r w) (X r w)))
  have hm : Tendsto (fun r => h.jumping label F a r w) (𝓝[<] t) (𝓝 (h.leftJumps label F a t w)) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [Ioo_mem_nhdsLT hv] with r hr
    exact hs r hr.1 hr.2
  exact hm.sub ((h.compensating_cont label hf he w).continuousWithinAt (s := Set.Iio t) (x := t))

variable [Nonempty S] [IsProbabilityMeasure μ] (hr : ℓ.Runs a)
include hr

theorem compensating_pred : Pred h.past a (J.compensating X label F a) :=
  (pred_iff _ _ _).mpr (predictable_continuous (h.compensating_adapted label hf he hr)
    (h.compensating_cont label hf he) a)

theorem leftComp_pred : Pred h.past a (h.leftComp label F a) := by
  rw [pred_iff]
  apply predictable_limit (h.compensated_adapted label hf he hr)
  intro t w
  have ht := Set.mem_Ici.mp t.property
  rcases ht.eq_or_lt with ht|ht
  · apply tendsto_nhds_of_eventually_eq
    apply Eventually.of_forall; intro n
    have hb : beforeTime a n t.val = a := le_antisymm
      ((beforeTime_estimate n ht.le).2.1.trans_eq ht.symm) (le_max_left _ _)
    rw [hb,← ht]
    simp [leftComp,leftJumps,StepPath.beforeSum,h.compensated_before label F (le_refl a),
      compensating_before _ _ _ _ (le_refl a)]
  exact (h.compensated_left label hf he t.val w).comp
    (tendsto_nhdsWithin_iff.mpr ⟨beforeTime_limit ht.le,Eventually.of_forall
      fun n => (beforeTime_estimate n ht.le).2.2 ht⟩)

end Chain
end Kawasaki.JumpSystem

