import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Relative entropy and transfer of events, §8, e:event. -/
open MeasureTheory InformationTheory Set Real Filter
open scoped ENNReal Topology
namespace Kawasaki
universe u
variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem entropy_test (h : klDiv P Q ≠ ∞) {f : Ω → ℝ}
    (hp : Integrable f P) (hq : Integrable (fun x => exp (f x)) Q) :
    (∫ x, f x ∂P) ≤ (klDiv P Q).toReal + log (∫ x, exp (f x) ∂Q) := by
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp h
  haveI : IsProbabilityMeasure (Q.tilted f) := isProbabilityMeasure_tilted hq
  have ht := ha.trans (absolutelyContinuous_tilted hq)
  have hnonneg := integral_llr_add_sub_measure_univ_nonneg ht
    (integrable_llr_tilted_right ha hp hi hq)
  rw [integral_llr_tilted_right ha hp hq hi, probReal_univ, probReal_univ] at hnonneg
  rw [toReal_klDiv_of_measure_eq ha (by simp)]
  linarith

theorem entropy_indicator (h : klDiv P Q ≠ ∞) {s : Set Ω} (hs : MeasurableSet s)
    (t : ℝ) (hsmall : Q.real s ≤ exp (-t)) :
    P.real s * t ≤ (klDiv P Q).toReal + log 2 := by
  let f := s.indicator (fun _ => t)
  have hp : Integrable f P := (integrable_const t).indicator hs
  have eq : (fun x => exp (f x)) = fun x => 1 + s.indicator (fun _ => exp t - 1) x := by
    ext x
    by_cases hx : x ∈ s <;> simp [f,hx]
  have hq : Integrable (fun x => exp (f x)) Q := by
    rw [eq]
    exact (integrable_const _).add ((integrable_const _).indicator hs)
  have h2 : (∫ x, exp (f x) ∂Q) ≤ 2 := by
    rw [eq, integral_add (integrable_const 1) ((integrable_const _).indicator hs),
      integral_const, probReal_univ, integral_indicator hs, setIntegral_const,
      smul_eq_mul, smul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_right hsmall (exp_pos t).le
    rw [← exp_add, neg_add_cancel, exp_zero] at hmul
    linarith [measureReal_nonneg (μ := Q) (s := s)]
  have hh := entropy_test h hp hq
  unfold f at hh
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul] at hh
  exact hh.trans (add_le_add_right (log_le_log (integral_exp_pos hq) h2) _)

theorem entropy_event {C : ℝ} (h : klDiv P Q ≠ ∞) (hC : (klDiv P Q).toReal ≤ C)
    {s : Set Ω} (hs : MeasurableSet s) (hq : 0 < Q.real s) (hq' : Q.real s < 1) :
    P.real s ≤ (C + log 2) / log (1 / Q.real s) := by
  have ht : 0 < log (1 / Q.real s) := log_pos ((one_lt_div hq).mpr hq')
  apply (le_div_iff₀ ht).mpr
  refine (entropy_indicator h hs _ ?_).trans (add_le_add_left hC _)
  rw [one_div, log_inv, neg_neg, exp_log hq]

/-- A single threshold works on all the varying microscopic path spaces. -/
theorem entropy_threshold (C ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P Q : Measure Ω)
      [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
      klDiv P Q ≠ ∞ → (klDiv P Q).toReal ≤ C →
      ∀ s : Set Ω, MeasurableSet s → Q.real s ≤ δ → P.real s < ε := by
  let t := max 1 ((C + log 2) / ε + 1)
  refine ⟨exp (-t), exp_pos _, ?_⟩
  intro Ω _ P Q _ _ h hC s hs hsmall
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc : C + log 2 < t * ε :=
    (div_lt_iff₀ hε).mp (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
  exact (mul_lt_mul_iff_left₀ ht).mp (by
    have he := entropy_indicator h hs t hsmall
    linarith)

/-- Valid also for a product filter, so it handles the two-step cutoff estimates. -/
theorem entropy_transfer {ι : Type*} {l : Filter ι} {Ω : ι → Type u}
    [∀ n, MeasurableSpace (Ω n)] (P Q : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (s : ∀ n, Set (Ω n)) (hs : ∀ n, MeasurableSet (s n))
    (h : ∀ n, klDiv (P n) (Q n) ≠ ∞) {C : ℝ} (hC : ∀ n, (klDiv (P n) (Q n)).toReal ≤ C)
    (hQ : Tendsto (fun n => (Q n).real (s n)) l (𝓝 0)) :
    Tendsto (fun n => (P n).real (s n)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,ht⟩ := entropy_threshold C ε hε
  filter_upwards [hQ.eventually (gt_mem_nhds hδ)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ht _ _ (h n) (hC n) _ (hs n) hn.le

end Kawasaki
