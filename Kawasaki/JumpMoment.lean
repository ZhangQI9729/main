import Kawasaki.TruncatedMark

/-! Remove the truncation by uniform pathwise convergence on a
full-measure set. No pathwise boundedness assumption on F remains. -/
open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace Kawasaki.JumpSystem.Chain
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F : Marked Ω I} {a b L p : ℝ}
    (h : Chain ℓ μ X) (label : S → S → I) [Nonempty S] [IsProbabilityMeasure μ]
    (hf : PredictableMark h.past a F) (hab : a ≤ b)
include hf hab

omit [Nonempty S] in
theorem stop_peak (w : Ω) (hi : ∀ i, IntegrableOn (fun t => F t w i) (Set.Ioc a b)) :
    Tendsto (fun n => peak (h.compensated label (stopMark n F) a) a b w)
      atTop (𝓝 (peak (h.compensated label F a) a b w)) := by
  apply peak_approx hab (fun n => h.comp_regular label (Nat.cast_nonneg n)
    (stopMark_bound n F) (hf.stop n) b) (h.stop_integral label hf w hi)
  filter_upwards [h.stop_jumps label F a b w] with n hn t ht
  rw [compensated,compensated,hn t ht.2,sub_sub_sub_cancel_left,abs_sub_comm]
  have hi1 := h.charge_integrable label (hf.stop n) (stopMark_bound n F).envelope
    (b := b) le_rfl w
  have hi2 := h.charge_sections label w hi
  have hs := Set.Ioc_subset_Ioc (le_refl a) ht.2
  unfold compensating
  rw [← integral_sub (hi1.mono_set hs) (hi2.mono_set hs),← norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_eq_abs]
  exact setIntegral_mono_set (hi1.sub hi2).abs (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ he => hs he)

variable [MeasurableSpace I] [MeasurableSingletonClass I]
    (hr : ℓ.Runs a) (hp : 2 ≤ p) (hL : 0 < L)
    (hd : J.Dominates X μ label a b L) (he : MarkLp μ a b L F p)
include hr hp hL hd he

theorem jump_moment :
    Integrable (fun w => peak (h.compensated label F a) a b w ^ p) μ ∧
    (∫ w, peak (h.compensated label F a) a b w ^ p ∂μ) ≤ mixedCost μ a b L F p := by
  have hh (n : ℕ) := h.comp_regular label (Nat.cast_nonneg n) (stopMark_bound n F) (hf.stop n) b
  apply limit_moment_ae (f := fun n w => peak (h.compensated label (stopMark n F) a) a b w ^ p)
  · intro n
    apply Measurable.pow_const
    apply (hh n).measurable hab
    intro t _
    have hmart := h.compensated_martingale label (hf.stop n) (stopMark_bound n F).localEnvelope hr
    exact ((hmart.stronglyMeasurable t).mono (h.past.le t)).measurable
  · exact fun n w => rpow_nonneg ((hh n).nonneg hab w) _
  · exact fun n => (h.peak_doob label (hf.stop n) (Nat.cast_nonneg n) (stopMark_bound n F)
      hr hab hp).1
  · exact fun n => h.mark_comparison label (hf.stop n) (Nat.cast_nonneg n) (stopMark_bound n F)
      hr hab hp hL.le hd he (stopMark_le n F)
  · filter_upwards [he.sections hp hf hL] with w hw
    exact (h.stop_peak label hf hab w hw).rpow_const (.inr (by linarith))

end Kawasaki.JumpSystem.Chain
