import Kawasaki.Joint

/-! Lebesgue time integrals along finite-state paths. -/
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}

def occupation (X : ℝ → Ω → S) (f : S → ℝ) (s t : ℝ) (w : Ω) :=
  ∫ r in s..t, f (X r w)

theorem occupation_bound (X : ℝ → Ω → S) (f : S → ℝ) (s t : ℝ) (w : Ω) :
    ‖occupation X f s t w‖ ≤ ‖f‖ * |t-s| :=
  intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => norm_le_pi_norm f (X r w)

def Schedule.Runs (ℓ : J.Schedule) (a : ℝ) := ∀ t, a ≤ t → ℓ.clock t = t

theorem Schedule.Runs.later {a s : ℝ} (hr : ℓ.Runs a) (has : a ≤ s) : ℓ.Runs s :=
  fun t ht => hr t (has.trans ht)

namespace Chain
variable (h : Chain ℓ μ X) (f : S → ℝ) (a s t : ℝ)
include h

theorem time_integrable (w : Ω) : IntervalIntegrable (fun r => f (X r w)) volume s t := by
  rw [intervalIntegrable_iff]
  unfold Set.uIoc
  exact Integrable.of_bound (h.time_measurable w f).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun _ => norm_le_pi_norm f _)

theorem occupation_add (w : Ω) :
    occupation X f a s w + occupation X f s t w = occupation X f a t w :=
  intervalIntegral.integral_add_adjacent_intervals (h.time_integrable f a s w)
    (h.time_integrable f s t w)

theorem continuous_occupation (w : Ω) : Continuous (fun r => occupation X f a r w) :=
  intervalIntegral.continuous_primitive (fun u v => h.time_integrable f u v w) a

theorem occupation_measurable : Measurable (occupation X f s t) := by
  have he := (h.joint f).stronglyMeasurable
  unfold occupation intervalIntegral
  exact (he.integral_prod_right'.sub he.integral_prod_right').measurable

theorem occupation_adapted (hst : s ≤ t) :
    StronglyMeasurable[h.past t] (occupation X f s t) := by
  have he : StronglyMeasurable[h.past t] (fun w => ∫ r in Set.Ioc s t, f (X (min r t) w)) :=
    @StronglyMeasurable.integral_prod_right' Ω ℝ ℝ (h.past t) _
      (volume.restrict (Set.Ioc s t)) _ _ _ _ (h.progressive t f).stronglyMeasurable
  convert he using 1
  funext w
  rw [occupation,intervalIntegral.integral_of_le hst]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  simp only [min_eq_left hr.2]

variable [IsProbabilityMeasure μ]

theorem occupation_lp (p : ℝ≥0∞) : MemLp (occupation X f s t) p μ :=
  MemLp.of_bound (h.occupation_measurable f s t).aestronglyMeasurable
    (‖f‖ * |t-s|) (Eventually.of_forall fun w => occupation_bound X f s t w)

theorem occupation_integrable : Integrable (occupation X f s t) μ :=
  memLp_one_iff_integrable.mp (h.occupation_lp f s t 1)

theorem occupation_swap (A : Set Ω) (hst : s ≤ t) :
    ∫ w in A, occupation X f s t w ∂μ = ∫ r in s..t, ∫ w in A, f (X r w) ∂μ := by
  simp only [occupation,intervalIntegral.integral_of_le hst]
  apply integral_integral_swap
  exact Integrable.of_bound (h.joint f).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun _ => norm_le_pi_norm f _)

theorem P_swap (A : Set Ω) (hst : s ≤ t) :
    ∫ w in A, (∫ r in s..t, J.P (r-s) f (X s w)) ∂μ =
      ∫ r in s..t, ∫ w in A, J.P (r-s) f (X s w) ∂μ := by
  simp only [intervalIntegral.integral_of_le hst]
  apply integral_integral_swap
  have hm : Measurable (fun p : Ω × ℝ => J.P (p.2-s) f (X s p.1)) := by
    letI : MeasurableSpace S := ⊤
    letI : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
    have hg : Measurable (fun p : S × ℝ => J.P (p.2-s) f p.1) :=
      measurable_from_prod_countable_right fun x =>
        ((J.P_cont f x).comp (continuous_id.sub continuous_const)).measurable
    exact hg.comp (((h.measurable s).comp measurable_fst).prodMk measurable_snd)
  apply Integrable.of_bound hm.aestronglyMeasurable ‖f‖
  have hr : ∀ᵐ p ∂((μ.restrict A).prod (volume.restrict (Set.Ioc s t))),
      p.2 ∈ Set.Ioc s t := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hr] with p hp
  rw [Real.norm_eq_abs]
  exact J.P_abs (sub_nonneg.mpr hp.1.le) (fun y => by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm f y) _

end Chain
end Kawasaki.JumpSystem
