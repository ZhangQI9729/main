import Kawasaki.MarkCongruence

/-! Local a.e. version of (marttail). No regularity or uniform
bound outside the interval under consideration is required. -/
open MeasureTheory Real Filter
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F : Marked Ω I} {a b C V x : ℝ}

def MarkBoundAE (μ : Measure Ω) (a b : ℝ) (F : Marked Ω I) (C : ℝ) :=
  ∀ᵐ w ∂μ, ∀ᵐ t ∂volume.restrict (Set.Ioc a b), ∀ i, |F t w i| ≤ C

omit [Fintype I] in
theorem MarkBoundAE.version {𝓕 : Filtration ℝ m} (hb : MarkBoundAE μ a b F C)
    (hf : PredictableMark 𝓕 a F) (hc : 0 ≤ C) :
    ∃ G, PredictableMark 𝓕 a G ∧ MarkBound G C ∧ MarkEq μ a b F G := by
  let G : Marked Ω I := fun t w i => if |F t w i| ≤ C then F t w i else 0
  refine ⟨G,fun i => (hf i).comp (F := fun x => if |x| ≤ C then x else 0)
    (Measurable.ite (measurableSet_le continuous_id.abs.measurable measurable_const)
      measurable_id measurable_const),?_,?_⟩
  · intro t w i
    unfold G
    split <;> simp_all
  filter_upwards [hb] with w hw
  filter_upwards [hw] with t ht
  exact funext fun i => (if_pos (ht i)).symm

namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I) [Nonempty S] [IsProbabilityMeasure μ]
    (hf : PredictableMark h.past a F) (hr : ℓ.Runs a) (hab : a ≤ b)
    (hb : MarkBoundAE μ a b F C)
include hf hr hab hb

theorem marttail_ae (hv : ∀ᵐ w ∂μ, J.variation X label F a b w ≤ V)
    (hc : 0 < C) (hv' : 0 < V) (hx : 0 < x) :
    μ.real {w | x ≤ peak (h.compensated label F a) a b w} ≤
      2*exp (-(min (x^2/V) (x/C) / 16)) := by
  obtain ⟨G,hg,hc',he⟩ := hb.version hf hc.le
  have hh := h.compensated_congr label hf hg hr hab he
  have hu : ∀ᵐ w ∂μ, J.variation X label G a b w ≤ V := by
    filter_upwards [hh,hv] with w hw hq
    exact hw.2.symm.le.trans hq
  refine le_trans (measureReal_congr ?_).le (h.marttail label hg hc' hr hab hu hc hv' hx)
  filter_upwards [hh] with w hw
  have he' : peak (h.compensated label F a) a b w = peak (h.compensated label G a) a b w :=
    iSup_congr fun t => congrArg abs (hw.1 _ t.property)
  exact congrArg (x ≤ ·) he'

theorem marttail_zero (hc : 0 ≤ C)
    (hz : C = 0 ∨ ∀ᵐ w ∂μ, J.variation X label F a b w ≤ 0) :
    ∀ᵐ w ∂μ, ∀ t ∈ Set.Icc a b, h.compensated label F a t w = 0 := by
  obtain ⟨G,hg,hc',he⟩ := hb.version hf hc
  have hh := h.compensated_congr label hf hg hr hab he
  rcases hz with hz|hz
  · subst C
    filter_upwards [hh] with w hw t ht
    rw [hw.1 t ht,h.zero_bound label hc']
    rfl
  have hu : ∀ᵐ w ∂μ, J.variation X label G a b w ≤ 0 := by
    filter_upwards [hh,hz] with w hw hq
    exact hw.2.symm.le.trans hq
  filter_upwards [hh,h.zero_variation label hg hc hc' hr hab hu] with w hw hq t ht
  exact (hw.1 t ht).trans (hq t ht)

end Chain
end Kawasaki.JumpSystem
