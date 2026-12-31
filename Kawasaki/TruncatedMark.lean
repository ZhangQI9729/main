import Kawasaki.MarkComparison
import Kawasaki.PeakLimit

/-! Truncation at absolute level n. The finitely many jump values
are unchanged eventually, simultaneously for all terminal times. -/
open MeasureTheory Real Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F : Marked Ω I} {a b : ℝ}

def stopMark (n : ℕ) (F : Marked Ω I) : Marked Ω I :=
  fun t w i => if |F t w i| ≤ n then F t w i else 0

omit [Fintype I] in
theorem PredictableMark.stop {𝓕 : Filtration ℝ m} (hf : PredictableMark 𝓕 a F) (n : ℕ) :
    PredictableMark 𝓕 a (stopMark n F) :=
  fun i => (hf i).comp (F := fun x => if |x| ≤ n then x else 0)
    (Measurable.ite (measurableSet_le continuous_id.abs.measurable measurable_const) measurable_id measurable_const)

omit [Fintype I] in
theorem stopMark_bound (n : ℕ) (F : Marked Ω I) : MarkBound (stopMark n F) n := by
  intro t w i
  unfold stopMark
  split <;> simp_all

omit [Fintype I] in
theorem stopMark_le (n : ℕ) (F : Marked Ω I) (t : ℝ) (w : Ω) (i : I) :
    |stopMark n F t w i| ≤ |F t w i| := by unfold stopMark; split <;> simp

theorem stopMark_eq (F : Marked Ω I) (t : ℝ) (w : Ω) :
    ∀ᶠ n in atTop, stopMark n F t w = F t w := by
  simp only [funext_iff]
  apply Filter.eventually_all.mpr
  intro i
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |F t w i|)] with n hn
  exact if_pos hn

namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)

theorem stop_jumps (F : Marked Ω I) (a b : ℝ) (w : Ω) :
    ∀ᶠ n in atTop, ∀ t ≤ b, h.jumping label (stopMark n F) a t w = h.jumping label F a t w := by
  have ht : ∀ᶠ n in atTop, ∀ r ∈ (h.regular w).jumps a b, stopMark n F r w = F r w :=
    (eventually_all_finset _).mpr fun r _ => stopMark_eq F r w
  filter_upwards [ht] with n hn t ht
  unfold jumping StepPath.jumpSum
  exact sum_congr rfl fun r hr => congrFun (hn r ((h.regular w).jumps_subset le_rfl ht hr)) _

include h in
theorem charge_sections (w : Ω) (hi : ∀ i, IntegrableOn (fun t => F t w i) (Set.Ioc a b)) :
    IntegrableOn (fun t => J.charge label (X t w) (F t w)) (Set.Ioc a b) := by
  apply integrable_finset_sum
  intro i _
  exact (hi i).bdd_mul (h.time_measurable w (J.diagonal (tag label i))).aestronglyMeasurable
    (c := ‖J.diagonal (tag label i)‖) (ae_of_all _ fun t =>
      norm_le_pi_norm (J.diagonal (tag label i)) (X t w))

theorem stop_integral [IsFiniteMeasure μ] (hf : PredictableMark h.past a F)
    (w : Ω) (hi : ∀ i, IntegrableOn (fun t => F t w i) (Set.Ioc a b)) :
    Tendsto (fun n => ∫ t in Set.Ioc a b, |J.charge label (X t w) (stopMark n F t w) -
      J.charge label (X t w) (F t w)|) atTop (𝓝 0) := by
  let U (t : ℝ) := J.charge label (X t w) (fun i => |F t w i|)
  have hu : IntegrableOn U (Set.Ioc a b) :=
    h.charge_sections label (F := fun t w i => |F t w i|) w fun i => (hi i).abs
  have hv := h.charge_sections label w hi
  have hn (n : ℕ) := h.charge_integrable label (hf.stop n) (stopMark_bound n F).envelope
    (b := b) le_rfl w
  rw [← integral_zero (μ := volume.restrict (Set.Ioc a b)) (G := ℝ)]
  apply tendsto_integral_of_dominated_convergence U (fun n =>
    ((hn n).sub hv).abs.aestronglyMeasurable) hu
  · intro n
    filter_upwards with t
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    simp only [Pi.sub_apply,U,charge]
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [← mul_sub,abs_mul,abs_of_nonneg (intensity_nonneg _ _ _ _)]
    apply mul_le_mul_of_nonneg_left _ (intensity_nonneg _ _ _ _)
    unfold stopMark
    split <;> simp
  filter_upwards with t
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [stopMark_eq F t w] with n hn
  simp [hn]

end Chain
end Kawasaki.JumpSystem
