import Kawasaki.RandomCompensation

/-! Predictable scalars on a half-line and an integrable envelope
on a fixed interval. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
open PredSpace
variable {Ω : Type} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ m}
    {a u b : ℝ} {f g : ℝ → Ω → ℝ}

namespace Pred

theorem const (c : ℝ) : Pred 𝓕 a (fun _ _ => c) := measurable_const

theorem add (hf : Pred 𝓕 a f) (hg : Pred 𝓕 a g) : Pred 𝓕 a (fun t w => f t w + g t w) :=
  Measurable.add hf hg

theorem sub (hf : Pred 𝓕 a f) (hg : Pred 𝓕 a g) : Pred 𝓕 a (fun t w => f t w - g t w) :=
  Measurable.sub hf hg

theorem mul (hf : Pred 𝓕 a f) (hg : Pred 𝓕 a g) : Pred 𝓕 a (fun t w => f t w * g t w) :=
  Measurable.mul hf hg

theorem comp (hf : Pred 𝓕 a f) {F : ℝ → ℝ} (hF : Measurable F) :
    Pred 𝓕 a (fun t w => F (f t w)) := hF.comp hf

theorem finset {ι : Type} (s : Finset ι) {F : ι → ℝ → Ω → ℝ}
    (hf : ∀ i ∈ s, Pred 𝓕 a (F i)) :
    Pred 𝓕 a (fun t w => ∑ i ∈ s, F i t w) :=
  Finset.measurable_fun_sum s (fun i hi => hf i hi)

theorem time (hf : Pred 𝓕 a f) (w : Ω) :
    Measurable (fun t => f (max a t) w) :=
  Measurable.comp hf (measurable_time 𝓕 a w)

theorem joint (hf : Pred 𝓕 a f) : Measurable (fun p : Ω × ℝ => f (max a p.2) p.1) :=
  Measurable.comp hf (measurable_atTime 𝓕 a)

theorem tail_event (hf : Pred 𝓕 a f) (hau : a ≤ u)
    {A : Set Ω} (ha : MeasurableSet[𝓕 u] A) :
    Pred 𝓕 a (fun t w => if u < t then A.indicator (f t) w else 0) := by
  let i : Set.Ici a := ⟨u,hau⟩
  have hm : MeasurableSet (tail 𝓕 a i A) :=
    MeasurableSpace.measurableSet_generateFrom (show tail 𝓕 a i A ∈ basis 𝓕 a from
      .inr ⟨i,A,ha,rfl⟩)
  have he : lift 𝓕 a (fun t w => if u < t then A.indicator (f t) w else 0) =
      (tail 𝓕 a i A).indicator (lift 𝓕 a f) := by
    funext ⟨t,w⟩
    have ht : (show PredSpace 𝓕 a from (t,w)) ∈ tail 𝓕 a i A ↔ u < t.val ∧ w ∈ A := Iff.rfl
    by_cases h : u < t.val ∧ w ∈ A
    · rw [Set.indicator_of_mem (ht.mpr h)]
      simp [lift,h.1,h.2]
    rw [Set.indicator_of_notMem (mt ht.mp h)]
    by_cases hh : u < t.val
    · simp [lift,hh,show w ∉ A from fun hw => h ⟨hh,hw⟩]
    simp [lift,hh]
  rw [Pred,he]
  exact Measurable.indicator hf hm

end Pred

def Envelope (μ : Measure Ω) (u b : ℝ) (f : ℝ → Ω → ℝ) : Prop :=
  ∃ H : Ω → ℝ, Integrable H μ ∧ ∀ w, ∀ t ∈ Set.Ioc u b, |f t w| ≤ H w

namespace Envelope
variable {μ : Measure Ω}

theorem of_bound [IsFiniteMeasure μ] {C : ℝ} (hc : ∀ w, ∀ t ∈ Set.Ioc u b, |f t w| ≤ C) :
    Envelope μ u b f := ⟨_,integrable_const C,hc⟩

theorem tail_event (hf : Envelope μ u b f) (A : Set Ω) :
    Envelope μ u b (fun t w => if u < t then A.indicator (f t) w else 0) := by
  obtain ⟨H,hH,he⟩ := hf
  refine ⟨H,hH,fun w t ht => ?_⟩
  dsimp only
  rw [if_pos ht.1]
  by_cases hw : w ∈ A
  · rw [Set.indicator_of_mem hw]; exact he w t ht
  rw [Set.indicator_of_notMem hw,abs_zero]
  exact (abs_nonneg _).trans (he w t ht)

theorem restrict (hf : Envelope μ a b f) (hau : a ≤ u) :
    Envelope μ u b f := by
  obtain ⟨H,hH,he⟩ := hf
  exact ⟨H,hH,fun w t ht => he w t ⟨hau.trans_lt ht.1,ht.2⟩⟩

theorem interval (hf : Envelope μ u b f) (hp : Pred 𝓕 a f) (hau : a ≤ u) (w : Ω) :
    IntegrableOn (fun t => f t w) (Set.Ioc u b) := by
  obtain ⟨H,_,he⟩ := hf
  have heq : (fun t => f t w) =ᵐ[volume.restrict (Set.Ioc u b)] fun t => f (max a t) w :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => by simp only [max_eq_right (hau.trans ht.1.le)]
  apply Integrable.of_bound ((hp.time w).aestronglyMeasurable.congr heq.symm) (H w)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs]; exact he w t ht

end Envelope
end Kawasaki.JumpSystem

