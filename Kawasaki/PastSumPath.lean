import Kawasaki.PastObserve

/-! A single càdlàg version of each convergent jump sum, vanishing at the left end. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F G : Marked Ω I}
    {a b t T C : ℝ} {w : Ω}
namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)

omit [Fintype I] in
theorem sum_increment (hs : h.sumsAt label F T w) (ha : a ≤ t) (ht : t ≤ T) :
    h.sumFromPast label F t w = h.sumFromPast label F a w + h.jumping label F a t w :=
  (h.sum_pieces label (h.sum_pieces label hs ht).1 ha).2

omit [Fintype I] in
theorem sum_right (hs : h.sumsAt label F T w) (ht : t < T) :
    ContinuousWithinAt (fun r => h.sumFromPast label F r w) (Set.Ici t) t := by
  obtain ⟨u,hu,hv⟩ := (h.regular w).right_sum t t
    (fun r => F r w (label (h.leftState r w) (X r w)))
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
  filter_upwards [Ico_mem_nhdsGE (lt_min ht hu)] with r hr
  have he : h.jumping label F t r w = h.jumping label F t t w :=
    hv r hr.1 (lt_min_iff.mp hr.2).2
  have hz := h.sum_increment label hs (le_rfl : t ≤ t) ht.le
  exact (h.sum_increment label hs hr.1 (lt_min_iff.mp hr.2).1.le).trans
    ((congrArg (_ + ·) he).trans hz.symm)

omit [Fintype I] in
theorem sum_left (hs : h.sumsAt label F T w) (ht : t ≤ T) :
    ∃ z, Tendsto (fun r => h.sumFromPast label F r w) (𝓝[<] t) (𝓝 z) := by
  obtain ⟨u,hu,hv⟩ := (h.regular w).left_sum (t-1) t
    (fun r => F r w (label (h.leftState r w) (X r w)))
  refine ⟨h.sumFromPast label F (t-1) w + h.leftJumps label F (t-1) t w,?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT (max_lt hu (by linarith : t-1 < t))] with r hr
  rw [h.sum_increment label hs (le_of_lt (max_lt_iff.mp hr.1).2) (hr.2.le.trans ht)]
  exact congrArg (_ + ·) (hv r (max_lt_iff.mp hr.1).1 hr.2).symm

variable [IsProbabilityMeasure μ] [Nonempty S]

theorem sum_measurable (hm : ∀ a, PredictableMark h.past a F)
    (hb : MarkBound F C) (hr : ∀ a, ℓ.Runs a)
    (hs : ∀ᵐ w ∂μ, h.sumsAt label F T w) (ht : t ≤ T) :
    AEStronglyMeasurable (h.sumFromPast label F t) μ := by
  have hi a := (h.mark_adapted label (hm (min a t)) hb.envelope le_rfl
      (hr _) (min_le_right _ t)).1.mono (h.past.le _) le_rfl
  apply aestronglyMeasurable_of_tendsto_ae atBot (fun a => (hi a).aestronglyMeasurable)
  filter_upwards [hs] with w hw
  apply (h.sum_pieces label hw ht).1.congr'
  filter_upwards [eventually_le_atBot t] with a ha
  rw [min_eq_left ha]

end Kawasaki.JumpSystem.Chain

