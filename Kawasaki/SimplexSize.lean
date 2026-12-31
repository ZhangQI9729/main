import Kawasaki.SimplexMark

/-! The last mixed norm is controlled by the lower-order maximal bound at each frozen mark and time. -/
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

variable [IsProbabilityMeasure μ] [Nonempty S] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem simplex_size {q : ℝ} (hq : 0 < q) (hc : 0 ≤ C) (hb : ∀ i d, |f i d| ≤ C)
    (hf : ∀ i, Measurable (f i)) (hr : ℓ.Runs a)
    (c : ι → ℝ) (j : ℕ) (d : I × ℝ) (hd : d.2 ∈ Set.Ioc a b) :
    let U := fun i => detMark Ω (f i)
    let P := peak (h.simplex label U (Nested.select f c d) a j) a b
    MemLp P (ENNReal.ofReal q) μ →
    markSize μ a (h.combo label U c a j) q d ≤ lpNorm P (ENNReal.ofReal q) μ := by
  intro U P hi
  have hm (i) : PredictableMark h.past a (U i) := det_pred (hf i) _ _
  have hu (i) : MarkBound (U i) C := fun _ _ _ => hb i _
  have hp := h.combo_pred label hc hu hm hr c j
  have he := h.combo_input_meas hp d
  have hle (w : Ω) : |markValue a (h.combo label U c a j) w d| ≤ P w := by
    rw [markValue,max_eq_right hd.1.le]
    exact h.simplex_step label hc hu hm hr c j hd w d.1
  rw [markSize,size_eq_lp hq he.aestronglyMeasurable]
  exact (past_dominate hi he.aestronglyMeasurable (ae_of_all _ hle)).2

omit [Nonempty S] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem simplex_zero {q : ℝ} (hq : 0 < q) (hab : a ≤ b) (U : ι → Marked Ω I)
    (c : ι → ℝ) :
    let P := peak (h.simplex label U c a 0) a b
    MemLp P (ENNReal.ofReal q) μ ∧ lpNorm P (ENNReal.ofReal q) μ = |∑ i, c i| := by
  intro P
  have hv : P = fun _ => |∑ i, c i| := by
    haveI : Nonempty (Set.Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
    funext w
    simp only [P,peak,simplex,ciSup_const]
  rw [hv,Auxiliary.fixed_lp μ _ hq,abs_abs]
  exact ⟨memLp_const _,rfl⟩

end Kawasaki.JumpSystem.Chain

