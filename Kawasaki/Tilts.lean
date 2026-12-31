import Kawasaki.WeakEntropy
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! §8, c:real. Simultaneous approximation of a law and its entropy by tilts. -/
open MeasureTheory InformationTheory Filter Real Set
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

namespace Kawasaki
variable {E : Type*} [MeasurableSpace E]

def BddTest (f : E → ℝ) : Prop := Measurable f ∧ ∃ M, ∀ x, |f x| ≤ M

theorem BddTest.integrable {f : E → ℝ} (hf : BddTest f) (μ : Measure E)
    [IsFiniteMeasure μ] : Integrable f μ ∧ Integrable (fun x => exp (f x)) μ := by
  obtain ⟨hm, M, hb⟩ := hf
  exact bounded_integrable hm hb

def tiltLaw (Q : ProbabilityMeasure E) (f : E → ℝ) (hf : BddTest f) : ProbabilityMeasure E :=
  ⟨(Q : Measure E).tilted f, isProbabilityMeasure_tilted (hf.integrable Q).2⟩

def tiltPair (Q : ProbabilityMeasure E) (f : E → ℝ) (hf : BddTest f) :
    ProbabilityMeasure E × ℝ≥0∞ :=
  (tiltLaw Q f hf, klDiv (tiltLaw Q f hf : Measure E) (Q : Measure E))

theorem tilt_integral (Q : ProbabilityMeasure E) (f : E → ℝ) (hf : BddTest f) (g : E → ℝ) :
    (∫ x, g x ∂(tiltLaw Q f hf : Measure E)) =
    (∫ x, exp (f x) * g x ∂(Q : Measure E)) / ∫ x, exp (f x) ∂(Q : Measure E) := by
  unfold tiltLaw
  rw [ProbabilityMeasure.coe_mk, integral_tilted, ← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by dsimp; rw [div_mul_eq_mul_div]

theorem tilt_entropy (Q : ProbabilityMeasure E) (f : E → ℝ) (hf : BddTest f) :
    klDiv (tiltLaw Q f hf : Measure E) (Q : Measure E) = ENNReal.ofReal (
      (∫ x, exp (f x) * f x ∂(Q : Measure E)) / (∫ x, exp (f x) ∂(Q : Measure E))
        - log (∫ x, exp (f x) ∂(Q : Measure E))) := by
  let P := tiltLaw Q f hf
  have ha : (P : Measure E) ≪ (Q : Measure E) := tilted_absolutelyContinuous _ _
  have hll : llr (P : Measure E) Q =ᵐ[(P : Measure E)] fun x => f x - log (∫ y, exp (f y) ∂(Q : Measure E)) :=
    ha.ae_le (log_rnDeriv_tilted_left_self (hf.integrable Q).2)
  have hi := (hf.integrable P).1
  have hllint : Integrable (llr (P : Measure E) Q) (P : Measure E) := by
    rw [integrable_congr hll]
    exact hi.sub (integrable_const _)
  rw [klDiv_of_ac_of_integrable ha hllint, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae hll, integral_sub hi (integrable_const _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, tilt_integral]

variable [MetricSpace E] [BorelSpace E]

theorem continuous_test (f : E →ᵇ ℝ) : BddTest (⇑f) :=
  ⟨f.continuous.measurable, ‖f‖, fun x => by simpa using f.norm_coe_le_norm x⟩

/-- A general criterion for the convergence of normalized tilts and their costs.
It is used below with varying reference laws, and with varying bounded tests. -/
theorem tilt_pair_tendsto {Q : ℕ → ProbabilityMeasure E} {q : ProbabilityMeasure E}
    {f : ℕ → E → ℝ} {g : E → ℝ} (hf : ∀ n, BddTest (f n)) (hg : BddTest g)
    (hn : Tendsto (fun n => ∫ x, exp (f n x) ∂(Q n : Measure E)) atTop
      (𝓝 (∫ x, exp (g x) ∂(q : Measure E))))
    (hh : Tendsto (fun n => ∫ x, exp (f n x) * f n x ∂(Q n : Measure E)) atTop
      (𝓝 (∫ x, exp (g x) * g x ∂(q : Measure E))))
    (hw : ∀ v : E →ᵇ ℝ, Tendsto (fun n => ∫ x, exp (f n x) * v x ∂(Q n : Measure E))
      atTop (𝓝 (∫ x, exp (g x) * v x ∂(q : Measure E)))) :
    Tendsto (fun n => tiltPair (Q n) (f n) (hf n)) atTop (𝓝 (tiltPair q g hg)) := by
  have hz := (integral_exp_pos (hg.integrable q).2).ne'
  unfold tiltPair
  apply Tendsto.prodMk_nhds
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro v
    simp_rw [tilt_integral]
    exact (hw v).div hn hz
  · simp_rw [tilt_entropy]
    exact ENNReal.tendsto_ofReal ((hh.div hn hz).sub (hn.log hz))

theorem tilt_fixed_test {Q : ℕ → ProbabilityMeasure E} {q : ProbabilityMeasure E}
    (hq : Tendsto Q atTop (𝓝 q)) (g : E →ᵇ ℝ) :
    Tendsto (fun n => tiltPair (Q n) g (continuous_test g)) atTop
      (𝓝 (tiltPair q g (continuous_test g))) := by
  let eg := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => exp (g x))
    g.continuous.rexp (exp ‖g‖) (fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans (g.norm_coe_le_norm x)))
  have hm := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hq
  exact tilt_pair_tendsto (Q := Q) (f := fun _ => ⇑g) (fun _ => continuous_test g)
    (continuous_test g) (hm eg) (hm (eg * g)) (fun v => hm (eg * v))

theorem tilt_fixed_reference (q : ProbabilityMeasure E) {f : ℕ → E → ℝ} {g : E → ℝ}
    (hf : ∀ n, BddTest (f n)) (hg : BddTest g) {M : ℝ} (hb : ∀ n x, |f n x| ≤ M)
    (ht : ∀ᵐ x ∂(q : Measure E), Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => tiltPair q (f n) (hf n)) atTop (𝓝 (tiltPair q g hg)) := by
  have he (n x) : ‖exp (f n x)‖ ≤ exp M := by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (abs_le.mp (hb n x)).2
  apply tilt_pair_tendsto (Q := fun _ => q) hf hg
  · exact tendsto_integral_of_dominated_convergence (fun _ => exp M)
      (fun n => (hf n).1.exp.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (he n)) (ht.mono fun _ hx => hx.rexp)
  · refine tendsto_integral_of_dominated_convergence (fun _ => exp M * M)
      (fun n => ((hf n).1.exp.mul (hf n).1).aestronglyMeasurable)
      (integrable_const _) ?_ (ht.mono fun _ hx => hx.rexp.mul hx)
    intro n
    refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    exact mul_le_mul (he n x) (hb n x) (norm_nonneg _) (exp_pos _).le
  · intro v
    refine tendsto_integral_of_dominated_convergence (fun _ => exp M * ‖v‖)
      (fun n => ((hf n).1.exp.mul v.continuous.measurable).aestronglyMeasurable)
      (integrable_const _) ?_ (ht.mono fun x hx => hx.rexp.mul_const (v x))
    intro n
    refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    exact mul_le_mul (he n x) (v.norm_coe_le_norm x) (norm_nonneg _) (exp_pos _).le

end Kawasaki
