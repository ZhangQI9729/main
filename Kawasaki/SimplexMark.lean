import Kawasaki.OrderedCombination

/-! The last integrand is the left limit of the lower-degree simplex integral, with the last kernel variable frozen. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F G : Marked Ω I}
    {a b t T C : ℝ} {w : Ω}
variable {ι : Type} [Fintype ι] {U : ι → Marked Ω I} {f : ι → I × ℝ → ℝ}
namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)

variable [IsProbabilityMeasure μ] [Nonempty S] (hc : 0 ≤ C) (hb : ∀ i, MarkBound (U i) C)
  (hm : ∀ x, PredictableMark h.past a (U x)) (hr : ℓ.Runs a)
include hc hb hm hr

theorem combo_peak (c : ι → ℝ) (j : ℕ) (ht : t ∈ Set.Ioc a b) (w : Ω) :
    |h.leftComp label (h.combo label U c a j) a t w| ≤
      peak (h.simplex label U c a (j+1)) a b w := by
  have he := h.combo_envelope label hc hb c a j
  have hp := h.combo_pred label hc hb hm hr c j
  apply le_of_tendsto (h.compensated_left label hp he t w).abs
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  exact (h.simplex_regular label hc hb hm hr c (ht.1.le.trans ht.2) (j+1)).le_peak
    ⟨hs.1.le,hs.2.le.trans ht.2⟩ w

theorem simplex_step (c : ι → ℝ) (j : ℕ) (ht : t ∈ Set.Ioc a b) (w : Ω) (i : I) :
    let d := fun x => c x * U x t w i
    |h.combo label U c a j t w i| ≤ peak (h.simplex label U d a j) a b w := by
  intro d
  cases j with
  | zero =>
    exact (h.simplex_regular label hc hb hm hr d (ht.1.le.trans ht.2) 0).le_peak
      ⟨ht.1.le,ht.2⟩ w
  | succ j =>
    have hp x := h.ordered_pred label hc (hb x) (hm x) hr j
    have he x := h.ordered_envelope label hc (hb x) a j t ht.1.le
    apply le_trans _ (h.combo_peak label hc hb hm hr d j ht w)
    rw [combo,combo,h.combine_left label hp he]
    apply le_of_eq
    congr 1
    apply sum_congr rfl
    intro x _
    simp only [orderedMark,d]
    ring

omit hc hb [Nonempty S] [IsProbabilityMeasure μ] hr hm [Fintype ι] in
theorem combo_input_meas [MeasurableSpace I] [MeasurableSingletonClass I]
    (hm : PredictableMark h.past a F) (d : I × ℝ) :
    Measurable (fun w => markValue a F w d) :=
  (hm.joint (I := I)).comp (measurable_id.prodMk measurable_const)

end Kawasaki.JumpSystem.Chain

