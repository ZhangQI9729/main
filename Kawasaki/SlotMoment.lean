import Kawasaki.TimeSlots
import Kawasaki.WeakApproximation

/-! A deterministic time mesh controls the full running supremum by
integrable estimates on each slot, with no independence requirement. -/
open MeasureTheory Filter Finset Real
noncomputable section
namespace Kawasaki.JumpSystem.Chain
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    {T p C u : ℝ} (h : Chain ℓ μ X) (f : S → ℝ)
include h

theorem eval_regular (a T : ℝ) : RegularOn (fun r w => f (X r w)) a T :=
  ⟨fun w t _ => h.right_eval f t w,fun w => ⟨‖f‖,fun _ _ => by
    rw [← norm_eq_abs]; exact norm_le_pi_norm _ _⟩⟩

variable [IsProbabilityMeasure μ]
theorem eval_peak_int (hT : 0 ≤ T) (hp : 0 ≤ p) :
    Integrable (fun w => peak (fun r w => f (X r w)) 0 T w ^ p) μ := by
  have hr := h.eval_regular f 0 T
  have hm := hr.measurable hT fun t _ => h.measurable_eval t f
  refine Integrable.of_bound (hm.pow_const p).aestronglyMeasurable (‖f‖^p) (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (rpow_nonneg (hr.nonneg hT w) _)]
  apply rpow_le_rpow (hr.nonneg hT w) _ hp
  apply peak_le hT
  intro t _
  rw [← norm_eq_abs]
  exact norm_le_pi_norm _ _

theorem slot_moment (hT : 0 ≤ T) (hp : 0 < p) (hu : 0 < u) (hu' : u ≤ 1)
    (hc : 0 ≤ C) (he : ∀ a : ℝ, ∃ Z : Ω → ℝ, Integrable Z μ ∧ (∫ w, Z w ∂μ) ≤ C ∧
      ∀ w, ∀ t ∈ Set.Icc a (a+u), |f (X t w)|^p ≤ Z w) :
    (∫ w, peak (fun t w => f (X t w)) 0 T w ^ p ∂μ) ≤ (T+1)/u * C := by
  choose Z hi hb hz using he
  let D (w : Ω) := ∑ j ∈ slots T u, Z (j*u) w
  have hn (a : ℝ) (w : Ω) : 0 ≤ Z a w :=
    (rpow_nonneg (abs_nonneg _) _).trans (hz a w a ⟨le_rfl,le_add_of_nonneg_right hu.le⟩)
  have hd (w : Ω) : 0 ≤ D w := sum_nonneg fun _ _ => hn _ w
  have hD : Integrable D μ := integrable_finset_sum _ fun _ _ => hi _
  have ht (w : Ω) : peak (fun t w => f (X t w)) 0 T w ^ p ≤ D w := by
    have hh : peak (fun t w => f (X t w)) 0 T w ≤ (D w)^p⁻¹ := by
      apply peak_le hT
      intro t ht
      obtain ⟨hj,ht'⟩ := slot_mem hu ht
      have hm : |f (X t w)|^p ≤ D w := (hz _ w _ ht').trans
        (single_le_sum (f := fun j : ℕ => Z (j*u) w) (fun _ _ => hn _ w) hj)
      exact (rpow_rpow_inv (abs_nonneg _) hp.ne').symm.le.trans
        (rpow_le_rpow (rpow_nonneg (abs_nonneg _) _) hm (by positivity))
    exact (rpow_le_rpow ((h.eval_regular f _ _).nonneg hT w) hh hp.le).trans_eq
      (rpow_inv_rpow (hd w) hp.ne')
  apply (integral_mono (h.eval_peak_int f hT hp.le) hD ht).trans
  unfold D
  rw [integral_finset_sum _ (fun _ _ => hi _)]
  apply (sum_le_sum fun _ _ => hb _).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (slots_card hT hu hu') hc

end Kawasaki.JumpSystem.Chain
