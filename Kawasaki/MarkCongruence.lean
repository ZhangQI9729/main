import Kawasaki.AuxVariationRate
import Kawasaki.ZeroVariation

/-! Modifications on predictable time-null sets. Compensation rules
out jumps at the exceptional marked times. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F G : Marked Ω I} {a b : ℝ}

def MarkEq (μ : Measure Ω) (a b : ℝ) (F G : Marked Ω I) :=
  ∀ᵐ w ∂μ, ∀ᵐ t ∂volume.restrict (Set.Ioc a b), F t w = G t w

def mismatch (F G : Marked Ω I) : Marked Ω I :=
  fun t w i => if F t w i - G t w i = 0 then 0 else 1

omit [Fintype I] in
theorem mismatch_pred {𝓕 : Filtration ℝ m} (hf : PredictableMark 𝓕 a F)
    (hg : PredictableMark 𝓕 a G) : PredictableMark 𝓕 a (mismatch F G) :=
  fun i => ((hf i).sub (hg i)).comp (F := fun x => if x = 0 then 0 else 1)
    (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_const)

omit [Fintype I] in
theorem mismatch_bound (F G : Marked Ω I) : MarkBound (mismatch F G) 1 := by
  intro t w i
  unfold mismatch
  split <;> norm_num

namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I) [Nonempty S] [IsProbabilityMeasure μ]
    (hf : PredictableMark h.past a F) (hg : PredictableMark h.past a G)
    (hr : ℓ.Runs a) (hab : a ≤ b) (he : MarkEq μ a b F G)
include hf hg hr hab he

theorem eq_at_jumps :
    ∀ᵐ w ∂μ, ∀ t ∈ (h.regular w).jumps a b, F t w (label (h.leftState t w) (X t w)) =
      G t w (label (h.leftState t w) (X t w)) := by
  have hh := h.mark_compensation label (mismatch_pred hf hg) (mismatch_bound F G).envelope
    le_rfl hr hab
  have hz : (∫ w, J.compensating X label (mismatch F G) a b w ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [he] with w hw
    apply integral_eq_zero_of_ae
    filter_upwards [hw] with t ht
    simp [charge,mismatch,ht]
  have hp (w t) : 0 ≤ mismatch F G t w (label (h.leftState t w) (X t w)) := by
    unfold mismatch
    split <;> norm_num
  have hy := (integral_eq_zero_iff_of_nonneg (fun w => sum_nonneg fun t _ => hp w t)
    hh.1).mp (hh.2.2.trans hz)
  filter_upwards [hy] with w hw t ht
  have hv := (sum_eq_zero_iff_of_nonneg (fun t _ => hp w t)).mp hw t ht
  simpa [mismatch,sub_eq_zero] using hv

theorem compensated_congr :
    ∀ᵐ w ∂μ, (∀ t ∈ Set.Icc a b, h.compensated label F a t w =
      h.compensated label G a t w) ∧
      J.variation X label F a b w = J.variation X label G a b w := by
  filter_upwards [he,h.eq_at_jumps label hf hg hr hab he] with w hw hj
  constructor
  · intro t ht
    unfold compensated
    congr 1
    · exact sum_congr rfl fun r hr' => hj r ((h.regular w).jumps_subset le_rfl ht.2 hr')
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc le_rfl ht.2) hw]
      with r hrg
    rw [hrg]
  apply integral_congr_ae
  filter_upwards [hw] with t ht
  simp only [ht]

end Chain
end Kawasaki.JumpSystem
