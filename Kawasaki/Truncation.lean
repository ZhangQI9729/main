import Kawasaki.Tilts

/-! §8. Approximation of a finite-entropy law includes sets where the density vanishes. -/
open MeasureTheory InformationTheory Filter Real Set
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Kawasaki

private theorem trunc_exp_est (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖exp (testLog n r)‖ ≤ r + 1 ∧
    ‖exp (testLog n r) * testLog n r‖ ≤ |r * log r| + 1 := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.norm_eq_abs]
  unfold testLog
  split
  next h =>
    subst r
    have h1 := mul_exp_neg_le_exp_neg_one (n : ℝ)
    have h2 : exp (-1) ≤ 1 := by simp
    simp only [abs_neg, Nat.abs_cast, zero_mul, abs_zero, zero_add]
    exact ⟨by simp, by rw [mul_comm]; exact h1.trans h2⟩
  next h =>
    split
    · rw [exp_log (lt_of_le_of_ne hr (Ne.symm h)), abs_mul, abs_of_nonneg hr]
      constructor <;> linarith
    · simp [hr]
      positivity

private theorem trunc_exp_lim {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n => exp (testLog n r)) atTop (𝓝 r) ∧
    Tendsto (fun n => exp (testLog n r) * testLog n r) atTop (𝓝 (r * log r)) := by
  rcases hr.eq_or_lt with hz|hp
  · subst r
    constructor
    · simpa [testLog, Function.comp_def] using
        tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    · have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [testLog, Function.comp_def, mul_comm] using h.neg
  · have h : ∀ᶠ n : ℕ in atTop, testLog n r = log r := by
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop |log r|)] with n hn
      simp [testLog, hp.ne', hn]
    constructor <;> apply tendsto_const_nhds.congr' <;>
      filter_upwards [h] with n hn <;> simp [hn, exp_log hp]

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

def tiltSet (q : ProbabilityMeasure E) : Set (ProbabilityMeasure E × ℝ≥0∞) :=
  range fun g : E →ᵇ ℝ => tiltPair q g (continuous_test g)

theorem bounded_tilt_mem_closure (q : ProbabilityMeasure E) {g : E → ℝ} (hg : BddTest g) :
    tiltPair q g hg ∈ closure (tiltSet q) := by
  obtain ⟨M,hb⟩ := hg.2
  obtain ⟨u,hc,hu,ht⟩ := continuous_approx (q : Measure E) hg.1 hb
  have hh (n) : BddTest (u n) := ⟨(hc n).measurable, M, hu n⟩
  apply mem_closure_of_tendsto (tilt_fixed_reference q hh hg hu ht)
  exact Eventually.of_forall fun n => ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (u n) (hc n) M (fun x => by simpa using hu n x), rfl⟩

theorem finite_entropy_mem_closure (p q : ProbabilityMeasure E)
    (h : klDiv (p : Measure E) q ≠ ∞) :
    (p, klDiv (p : Measure E) q) ∈ closure (tiltSet q) := by
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp h
  let r (x : E) := ((p : Measure E).rnDeriv q x).toReal
  have hn (x) : 0 ≤ r x := ENNReal.toReal_nonneg
  have hr : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  let f (n : ℕ) (x : E) := testLog n (r x)
  have hf (n) : BddTest (f n) := by
    refine ⟨?_, n, fun _ => testLog_bound n _⟩
    unfold f testLog
    exact Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const
      (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hr.log)
        measurable_const) hr.log measurable_const)
  have hdom : Integrable (fun x => r x + 1) (q : Measure E) :=
    Measure.integrable_toReal_rnDeriv.add (integrable_const _)
  have hnrm : Tendsto (fun n => ∫ x, exp (f n x) ∂(q : Measure E)) atTop (𝓝 1) := by
    have one : (∫ x, r x ∂(q : Measure E)) = 1 := by
      simpa [r] using (integral_rnDeriv_smul (f := fun _ => (1:ℝ)) ha)
    rw [← one]
    exact tendsto_integral_of_dominated_convergence _ (fun n => (hf n).1.exp.aestronglyMeasurable)
      hdom (fun n => ae_of_all _ fun x => (trunc_exp_est n (hn x)).1)
      (ae_of_all _ fun x => (trunc_exp_lim (hn x)).1)
  have hcost : Tendsto (fun n => ∫ x, exp (f n x) * f n x ∂(q : Measure E)) atTop
      (𝓝 (∫ x, llr (p : Measure E) q x ∂(p : Measure E))) := by
    rw [← integral_rnDeriv_mul_log ha]
    have hdom' : Integrable (fun x => |r x * log (r x)| + 1) (q : Measure E) :=
      ((integrable_rnDeriv_mul_log_iff ha).mpr hi).abs.add (integrable_const _)
    exact tendsto_integral_of_dominated_convergence _
      (fun n => ((hf n).1.exp.mul (hf n).1).aestronglyMeasurable) hdom'
      (fun n => ae_of_all _ fun x => (trunc_exp_est n (hn x)).2)
      (ae_of_all _ fun x => (trunc_exp_lim (hn x)).2)
  have hp : Tendsto (fun n => tiltLaw q (f n) (hf n)) atTop (𝓝 p) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro v
    have hv : Tendsto (fun n => ∫ x, exp (f n x) * v x ∂(q : Measure E)) atTop
        (𝓝 (∫ x, v x ∂(p : Measure E))) := by
      rw [← integral_rnDeriv_smul ha]
      refine tendsto_integral_of_dominated_convergence _
        (fun n => ((hf n).1.exp.mul v.continuous.measurable).aestronglyMeasurable)
        (hdom.mul_const ‖v‖) ?_ (ae_of_all _ fun x => (trunc_exp_lim (hn x)).1.mul_const (v x))
      intro n
      refine ae_of_all _ fun x => ?_
      rw [norm_mul]
      exact mul_le_mul (trunc_exp_est n (hn x)).1 (v.norm_coe_le_norm x)
        (norm_nonneg _) (by linarith [hn x])
    simp_rw [tilt_integral]
    simpa only [div_one] using hv.div hnrm one_ne_zero
  have he : Tendsto (fun n => klDiv (tiltLaw q (f n) (hf n) : Measure E) q) atTop
      (𝓝 (klDiv (p : Measure E) q)) := by
    simp_rw [tilt_entropy]
    rw [klDiv_of_ac_of_integrable ha hi, probReal_univ, probReal_univ, add_sub_cancel_right]
    simpa only [div_one, log_one, sub_zero] using
      ENNReal.tendsto_ofReal ((hcost.div hnrm one_ne_zero).sub (hnrm.log one_ne_zero))
  exact isClosed_closure.mem_of_tendsto (hp.prodMk_nhds he)
    (Eventually.of_forall fun n => bounded_tilt_mem_closure q (hf n))

end Kawasaki
