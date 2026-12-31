import Kawasaki.MarkCombination

/-! Predictable row combinations in each tensor degree, with all moments on every finite window. -/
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

def combo (U : ι → Marked Ω I) (c : ι → ℝ) (a : ℝ) (j : ℕ) :=
  combineMark c (fun x => h.orderedMark label (U x) a j)

def simplex (U : ι → Marked Ω I) (c : ι → ℝ) (a : ℝ) : ℕ → ℝ → Ω → ℝ
  | 0 => fun _ _ => ∑ x, c x
  | j+1 => h.compensated label (h.combo label U c a j) a

variable [IsProbabilityMeasure μ] [Nonempty S] (hc : 0 ≤ C) (hb : ∀ i, MarkBound (U i) C)
include hc hb

theorem combo_bound (c : ι → ℝ) (ha : a ≤ b) (j : ℕ) :
    ∃ Z : Ω → ℝ, AllLp μ Z ∧ (∀ w, 0 ≤ Z w) ∧
      ∀ w, ∀ t ∈ Set.Ioc a b, ∀ i, |h.combo label U c a j t w i| ≤ Z w := by
  choose Y hy hp hd using fun x => h.ordered_bound label hc (hb x) ha j
  refine ⟨_,AllLp.finset (u := fun x w => |c x| * Y x w) univ
    (fun x _ => (AllLp.const _).mul (hy x)),fun w => sum_nonneg fun _ _ =>
      mul_nonneg (abs_nonneg _) (hp _ w),fun w t ht i => ?_⟩
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hd x w t ht i) (abs_nonneg _)

theorem combo_envelope (c : ι → ℝ) (a : ℝ) (j : ℕ) :
    LocalEnvelope μ a (h.combo label U c a j) := by
  intro b ha i
  obtain ⟨Z,hz,_,he⟩ := h.combo_bound label hc hb c ha j
  exact ⟨_,hz.integrable,fun w t ht => he w t ht i⟩

variable (hm : ∀ x, PredictableMark h.past a (U x)) (hr : ℓ.Runs a)
include hm hr

theorem combo_pred (c : ι → ℝ) (j : ℕ) :
    PredictableMark h.past a (h.combo label U c a j) :=
  combine_pred (fun x => h.ordered_pred label hc (hb x) (hm x) hr j) c

theorem simplex_regular (c : ι → ℝ) (ha : a ≤ b) (j : ℕ) :
    RegularOn (h.simplex label U c a j) a b := by
  cases j with
  | zero => exact ⟨fun _ _ _ => continuousWithinAt_const,fun _ => ⟨|∑ x, c x|,fun _ _ => le_rfl⟩⟩
  | succ j =>
    have hp := h.combo_pred label hc hb hm hr c j
    have he := h.combo_envelope label hc hb c a j
    obtain ⟨Z,hz,hn,hg⟩ := h.combo_bound label hc hb c ha j
    refine ⟨fun w t _ => h.compensated_right label hp he t w, fun w =>
      ⟨Z w + h.budget (Z w) a b w,fun t ht => ?_⟩⟩
    let F := h.combo label U c a j
    have hd : |h.compensated label F a t w - h.leftComp label F a t w| ≤ Z w := by
      rw [h.comp_jump]
      split
      · rename_i hmem
        exact hg w t ⟨((h.regular w).mem_jumps.mp hmem).1.1,ht.2⟩ _
      rw [abs_zero]; exact hn w
    have hl := (abs_sub_abs_le_abs_sub _ _).trans hd
    exact (sub_le_iff_le_add.mp hl).trans (add_le_add le_rfl
      (h.left_budget label (hn w) w (hg w) ht))

theorem ordered (c : ι → ℝ) (j : ℕ) (ht : a ≤ t) (w : Ω) :
    ∑ x, c x * h.iterated label (U x) a j t w =
      (j.factorial:ℝ) * h.simplex label U c a j t w := by
  cases j with
  | zero => simp [iterated,simplex]
  | succ j =>
    have hp x := h.ordered_pred label hc (hb x) (hm x) hr j
    have he x := h.ordered_envelope label hc (hb x) a j t ht
    rw [simplex,combo,h.combine_integral label hp he,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Kawasaki.JumpSystem.Chain

