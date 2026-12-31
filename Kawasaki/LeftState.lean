import Kawasaki.Predictable

/-! Finitely many jumps on compact intervals. The Lebesgue integral
is unchanged when the state is replaced by its predictable left limit. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Kawasaki.JumpSystem

namespace StepPath
variable {S : Type} {w : ℝ → S} (h : StepPath w)

def pre (t : ℝ) := (h.2 t).choose_spec.2.choose

theorem pre_spec (t : ℝ) :
    ∃ v < t, ∀ r, v < r → r < t → w r = h.pre t :=
  ⟨_,(h.2 t).choose_spec.1,(h.2 t).choose_spec.2.choose_spec⟩

theorem pre_eq {v t : ℝ} {z : S} (hv : v < t) (he : ∀ r, v < r → r < t → w r = z) :
    h.pre t = z := by
  obtain ⟨a,ha,hz⟩ := h.pre_spec t
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt ha hv)
  exact (hz r (max_lt_iff.mp hr).1 hr').symm.trans (he r (max_lt_iff.mp hr).2 hr')

theorem jump_isolated (t : ℝ) :
    ∃ U ∈ 𝓝 t, ∀ r ∈ U, h.pre r ≠ w r → r = t := by
  obtain ⟨v,hv,he⟩ := h.pre_spec t
  obtain ⟨u,hu,hf⟩ := h.1 t
  refine ⟨Set.Ioo v u,Ioo_mem_nhds hv hu,?_⟩
  intro r hr hne
  rcases lt_trichotomy r t with hrt|hrt|hrt
  · exact (hne (h.pre_eq hr.1 fun q hvq hqr =>
      (he q hvq (hqr.trans hrt)).trans (he r hr.1 hrt).symm)).elim
  · exact hrt
  · exact (hne (h.pre_eq hrt fun q htq hqr =>
      (hf q htq.le (hqr.trans hr.2)).trans (hf r hrt.le hr.2).symm)).elim

theorem finite_jumps (a b : ℝ) :
    {r ∈ Set.uIcc a b | h.pre r ≠ w r}.Finite := by
  apply (isCompact_uIcc (a := a) (b := b)).induction_on
    (p := fun D => {r ∈ D | h.pre r ≠ w r}.Finite)
  · simp
  · exact fun _ _ he hu => hu.subset fun _ hr => ⟨he hr.1,hr.2⟩
  · intro D E hD hE
    exact (hD.union hE).subset fun r hr =>
      hr.1.elim (fun he => Or.inl ⟨he,hr.2⟩) (fun he => Or.inr ⟨he,hr.2⟩)
  · intro x _
    obtain ⟨U,hU,hu⟩ := h.jump_isolated x
    exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,
      (Set.finite_singleton x).subset fun r hr => hu r hr.1 hr.2⟩

theorem integral_pre (a b : ℝ) (f : S → ℝ) :
    (∫ r in a..b, f (h.pre r)) = ∫ r in a..b, f (w r) := by
  apply intervalIntegral.integral_congr_ae
  have hh : ∀ᵐ r : ℝ, r ∉ {r ∈ Set.uIcc a b | h.pre r ≠ w r} :=
    ae_iff.mpr (by simpa using (h.finite_jumps a b).measure_zero volume)
  filter_upwards [hh] with r hr hr'
  exact congrArg f (Classical.byContradiction fun he => hr ⟨Set.uIoc_subset_uIcc hr',he⟩)

theorem backward : StepPath (fun t => h.pre (-t)) := by
  constructor
  · intro t
    obtain ⟨v,hv,he⟩ := h.pre_spec (-t)
    refine ⟨-v,by linarith,fun r htr hrv => ?_⟩
    exact h.pre_eq (by linarith : v < -r) fun q hvq hqr => he q hvq (by linarith)
  · intro t
    obtain ⟨u,hu,he⟩ := h.1 (-t)
    refine ⟨-u,by linarith,w (-t),fun r hur hrt => ?_⟩
    exact h.pre_eq (by linarith : -t < -r) fun q htq hqr => he q htq.le (by linarith)

end StepPath

namespace Chain
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    (h : Chain ℓ μ X)

def leftState (t : ℝ) (w : Ω) := (h.regular w).pre t

def preState (a : ℝ) (t : Set.Ici a) (w : Ω) :=
  if t.val = a then X a w else h.leftState t.val w

theorem left_integral (a b : ℝ) (f : S → ℝ) (w : Ω) :
    (∫ r in a..b, f (h.leftState r w)) = occupation X f a b w :=
  (h.regular w).integral_pre a b f

theorem preState_predictable (a : ℝ) (f : S → ℝ) :
    IsPredictable (afterStart h.past a) (fun t w => f (h.preState a t w)) := by
  have ha : StronglyAdapted h.past (fun r w => f (X r w)) :=
    fun r => (h.adapted_eval (le_refl r) f).stronglyMeasurable
  apply predictable_limit ha
  intro t w
  apply tendsto_nhds_of_eventually_eq
  have ht := Set.mem_Ici.mp t.property
  rcases ht.eq_or_lt with he|he
  · apply Eventually.of_forall; intro n
    have h0 : beforeTime a n t.val = a :=
      le_antisymm ((beforeTime_estimate n ht).2.1.trans_eq he.symm) (le_max_left _ _)
    simp only [preState,if_pos he.symm,h0]
  · obtain ⟨v,hv,hz⟩ := (h.regular w).pre_spec t.val
    filter_upwards [(beforeTime_limit ht).eventually (lt_mem_nhds hv)] with n hn
    rw [preState,if_neg he.ne']
    exact congrArg f (hz _ hn ((beforeTime_estimate n ht).2.2 he))

theorem compensator_predictable (a : ℝ) (f g : S → ℝ) :
    IsPredictable (afterStart h.past a) (fun t => J.compensator X f g a t.val) :=
  predictable_continuous (h.compensator_adapted f g a) (h.compensator_cont f g a) a

end Chain
end Kawasaki.JumpSystem
