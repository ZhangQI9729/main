import Kawasaki.PairedMark

/-! Iterated integrands indexed by the number of strictly earlier jumps, with every left limit taken before the current mark. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F G : Marked Ω I}
    {a b t C : ℝ}
namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)

def orderedMark (F : Marked Ω I) (a : ℝ) : ℕ → Marked Ω I
  | 0 => F
  | j+1 => fun t w i => h.leftComp label (orderedMark F a j) a t w * F t w i

def iterated (F : Marked Ω I) (a : ℝ) : ℕ → ℝ → Ω → ℝ
  | 0 => fun _ _ => 1
  | j+1 => fun t w => ((j+1).factorial:ℝ) *
      h.compensated label (h.orderedMark label F a j) a t w

theorem iterated_one (F : Marked Ω I) (a : ℝ) :
    h.iterated label F a 1 = h.compensated label F a := by
  funext t w
  simp [iterated,orderedMark]

/-- Pathwise bound with random envelope. The bound is required only on the interval of integration. -/
theorem left_budget (hc : 0 ≤ C) (w : Ω) (hf : ∀ s ∈ Set.Ioc a b, ∀ i, |F s w i| ≤ C)
    (ht : t ∈ Set.Icc a b) : |h.leftComp label F a t w| ≤ h.budget C a b w := by
  rw [leftComp,budget]
  apply (abs_sub _ _).trans (add_le_add _ _)
  · rw [← h.jumpSum_const]
    apply (abs_sum_le_sum_abs _ _).trans
    have hs := Subset.trans (filter_subset (fun r => r < t) _)
      ((h.regular w).jumps_subset (le_refl a) ht.2)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => hc))
    exact sum_le_sum fun r hr => hf _ ((h.regular w).mem_jumps.mp (hs hr)).1 _
  rw [compensating,← intervalIntegral.integral_of_le ht.1,← Real.norm_eq_abs]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl a))
    (mul_nonneg J.ceiling_nonneg hc))
  rw [← abs_of_nonneg (sub_nonneg.mpr ht.1)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  rw [Set.uIoc_of_le ht.1] at hr
  rw [Real.norm_eq_abs]
  exact charge_bound label J _ hc (hf _ ⟨hr.1,hr.2.trans ht.2⟩)

variable [IsProbabilityMeasure μ] [Nonempty S]

theorem ordered_bound (hc : 0 ≤ C) (hf : MarkBound F C) (hab : a ≤ b) (j : ℕ) :
    ∃ Z : Ω → ℝ, AllLp μ Z ∧ (∀ w, 0 ≤ Z w) ∧
      ∀ w, ∀ t ∈ Set.Ioc a b, ∀ i, |h.orderedMark label F a j t w i| ≤ Z w := by
  induction j with
  | zero => exact ⟨_,AllLp.const C,fun _ => hc,fun w t _ i => hf t w i⟩
  | succ j ih =>
    obtain ⟨Z,hz,hp,he⟩ := ih
    have hi : AllLp μ (fun w => h.budget (Z w) a b w) :=
      (hz.mul (h.count_allLp hab)).add (((AllLp.const J.ceiling).mul hz).mul (AllLp.const (b-a)))
    refine ⟨_,hi.mul (AllLp.const C),fun w => mul_nonneg (h.budget_nonneg (hp w) hab w) hc,?_⟩
    intro w t ht i
    rw [orderedMark,abs_mul]
    exact mul_le_mul (h.left_budget label (hp w) w (he w) ⟨ht.1.le,ht.2⟩)
      (hf _ _ _) (abs_nonneg _) (h.budget_nonneg (hp w) hab w)

theorem ordered_envelope (hc : 0 ≤ C) (hf : MarkBound F C) (a : ℝ) (j : ℕ) :
    LocalEnvelope μ a (h.orderedMark label F a j) := by
  intro b hab i
  obtain ⟨Z,hz,_,he⟩ := h.ordered_bound label hc hf hab j
  exact ⟨Z,hz.integrable,fun w t ht => he _ _ ht _⟩

theorem ordered_pred (hc : 0 ≤ C) (hf : MarkBound F C) (hm : PredictableMark h.past a F)
    (hr : ℓ.Runs a) (j : ℕ) : PredictableMark h.past a (h.orderedMark label F a j) := by
  induction j with
  | zero => exact hm
  | succ j ih =>
    exact fun i => (h.leftComp_pred label ih (h.ordered_envelope label hc hf a j) hr).mul (hm i)

end Kawasaki.JumpSystem.Chain

