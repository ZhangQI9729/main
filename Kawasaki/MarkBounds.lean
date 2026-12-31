import Kawasaki.MarkPaths

/-! Bounds valid simultaneously at all times, including jump times. -/
open MeasureTheory Real Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F : Marked Ω I}
    {a t T C : ℝ}

theorem compensating_bound (J : JumpSystem S B) (X : ℝ → Ω → S) (label : S → S → I)
    (hc : 0 ≤ C) (hf : MarkBound F C) (ht : t ∈ Set.Icc a T) (w : Ω) :
    |J.compensating X label F a t w| ≤ J.ceiling*C*(T-a) := by
  rw [compensating,← intervalIntegral.integral_of_le ht.1,← Real.norm_eq_abs]
  have hu := J.ceiling_nonneg
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl a))
    (mul_nonneg hu hc))
  rw [← abs_of_nonneg (sub_nonneg.mpr ht.1)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r _
  rw [Real.norm_eq_abs]
  exact charge_bound label J _ hc (hf r w)

namespace Chain
variable (h : Chain ℓ μ X)

def budget (C a T : ℝ) (w : Ω) := C*h.jumpCount a T w + J.ceiling*C*(T-a)

theorem budget_nonneg (hc : 0 ≤ C) (ht : a ≤ T) (w : Ω) : 0 ≤ h.budget C a T w :=
  add_nonneg (mul_nonneg hc (h.jumpCount_nonneg _ _ _))
    (mul_nonneg (mul_nonneg J.ceiling_nonneg hc) (sub_nonneg.mpr ht))

variable (label : S → S → I) (hc : 0 ≤ C) (hf : MarkBound F C)
include hc hf

theorem jump_bound (a t : ℝ) (w : Ω) :
    |h.compensated label F a t w - h.leftComp label F a t w| ≤ C := by
  rw [h.comp_jump]
  split
  · exact hf _ _ _
  rw [abs_zero]; exact hc

theorem comp_bound (ht : t ∈ Set.Icc a T) (w : Ω) :
    |h.compensated label F a t w| ≤ h.budget C a T w := by
  rw [compensated,budget]
  apply (abs_sub _ _).trans (add_le_add _ (compensating_bound _ _ _ hc hf ht w))
  rw [← h.jumpSum_const]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum fun _ _ => hf _ _ _).trans (sum_le_sum_of_subset_of_nonneg
    ((h.regular w).jumps_subset le_rfl ht.2) (fun _ _ _ => hc))

theorem leftComp_bound (ht : t ∈ Set.Icc a T) (w : Ω) :
    |h.leftComp label F a t w| ≤ h.budget C a T w := by
  rw [leftComp,budget]
  apply (abs_sub _ _).trans (add_le_add _ (compensating_bound _ _ _ hc hf ht w))
  rw [← h.jumpSum_const]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum fun _ _ => hf _ _ _).trans (sum_le_sum_of_subset_of_nonneg
    (Subset.trans (filter_subset _ _) ((h.regular w).jumps_subset le_rfl ht.2)) (fun _ _ _ => hc))

variable [Nonempty S] [IsProbabilityMeasure μ]

omit hc hf in
theorem budget_allLp (C : ℝ) (ht : a ≤ T) : AllLp μ (h.budget C a T) :=
  ((AllLp.const C).mul (h.count_allLp ht)).add (AllLp.const _)

omit hf in
theorem budget_exp (ht : a ≤ T) :
    Integrable (fun w => exp (h.budget C a T w)) μ := by
  simp only [budget,exp_add]
  exact (h.count_exp ht hc).1.mul_const _

variable (hp : PredictableMark h.past a F) (hr : ℓ.Runs a)
include hp hr

theorem compensated_allLp (ht : a ≤ t) : AllLp μ (h.compensated label F a t) := by
  have hm := (h.compensated_adapted label hp hf.localEnvelope hr t).mono (h.past.le t)
  apply (h.budget_allLp C ht).mono hm.aestronglyMeasurable (C := 1)
  intro w
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (h.budget_nonneg hc ht w)]
  exact h.comp_bound label hc hf ⟨ht,le_rfl⟩ w

omit hr [Nonempty S] in
theorem comp_regular (T : ℝ) : RegularOn (h.compensated label F a) a T :=
  ⟨fun w r _ => h.compensated_right label hp hf.localEnvelope r w,
    fun w => ⟨_,fun _ ht => h.comp_bound label hc hf ht w⟩⟩

end Chain
end Kawasaki.JumpSystem

