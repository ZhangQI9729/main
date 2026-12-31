import Kawasaki.EntropyDual
import Kawasaki.BorelVersions
import Kawasaki.PathEntropy
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! §8, p:limit-entropy, Step 2. Joint weak lower semicontinuity and
the initial-entropy bound after passage to a common observation space. -/
open MeasureTheory InformationTheory Filter Real
open scoped ENNReal Topology BoundedContinuousFunction

namespace Kawasaki
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

theorem continuous_approx (μ : Measure E) [IsFiniteMeasure μ]
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) :
    ∃ g : ℕ → E → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n x, |g n x| ≤ M) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  have hm : MemLp f 1 μ := memLp_one_iff_integrable.mpr (bounded_integrable hf hb).1
  choose v hv hvm using fun n : ℕ =>
    hm.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
      (ε := (n : ℝ≥0∞)⁻¹) (by simp)
  have hvlim : TendstoInMeasure μ (fun n => ⇑(v n)) atTop f := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      (fun n => (hvm n).aestronglyMeasurable) hf.aestronglyMeasurable ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le _) ?_
    intro n
    exact (eLpNorm_sub_comm (v n) f 1 μ).le.trans (hv n)
  obtain ⟨u, _, hu⟩ := hvlim.exists_seq_tendsto_ae
  let g (n : ℕ) (x : E) := max (-M) (min M (v (u n) x))
  refine ⟨g, fun n => continuous_const.max (continuous_const.min (v (u n)).continuous),
    ?_, ?_⟩
  · intro n x
    have hm' := abs_le.mp (hb x)
    exact abs_le.mpr ⟨le_max_left _ _, max_le (hm'.1.trans hm'.2) (min_le_left _ _)⟩
  · filter_upwards [hu] with x hx
    have h := (tendsto_const_nhds (x := -M)).max ((tendsto_const_nhds (x := M)).min hx)
    rw [min_eq_right (abs_le.mp (hb x)).2, max_eq_right (abs_le.mp (hb x)).1] at h
    exact h

theorem entropy_le_of_continuous {P Q : Measure E} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {C : ℝ≥0∞}
    (h : ∀ f : E → ℝ, Continuous f → ∀ M, (∀ x, |f x| ≤ M) → entropyScore P Q f ≤ C) :
    klDiv P Q ≤ C := by
  apply entropy_le_of_scores
  intro f hf M hb
  obtain ⟨g, hgc, hgb, hgl⟩ := continuous_approx (P + Q) hf hb
  obtain ⟨hgp, hgq⟩ := ae_add_measure_iff.mp hgl
  have ha := tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (hgc n).aestronglyMeasurable) (integrable_const M)
    (fun n => ae_of_all _ fun x => by simpa using hgb n x) hgp
  have he : Tendsto (fun n => ∫ x, exp (g n x) ∂Q) atTop (𝓝 (∫ x, exp (f x) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => exp M)
      (fun n => (hgc n).rexp.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_exp.mpr (abs_le.mp (hgb n x)).2
    · exact hgq.mono fun _ hx => hx.rexp
  exact le_of_tendsto' (ENNReal.tendsto_ofReal ((ha.add_const 1).sub he))
    (fun n => h (g n) (hgc n) M (hgb n))

theorem weak_entropy_liminf {ι : Type*} {l : Filter ι} [l.NeBot]
    {P Q : ι → ProbabilityMeasure E} {p q : ProbabilityMeasure E}
    (hp : Tendsto P l (𝓝 p)) (hq : Tendsto Q l (𝓝 q)) :
    klDiv (p : Measure E) q ≤ liminf (fun n => klDiv (P n : Measure E) (Q n)) l := by
  apply entropy_le_of_continuous
  intro f hf M hb
  let F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M
    (fun x => by simpa using hb x)
  let G := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => exp (f x))
    hf.rexp (exp M) (fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (abs_le.mp (hb x)).2)
  have ht : Tendsto (fun n => entropyScore (P n) (Q n) f) l (𝓝 (entropyScore p q f)) :=
    ENNReal.tendsto_ofReal (((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      hp F).add_const 1).sub (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hq G))
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun _ => entropyScore_le hf.measurable hb)

/-- The two observed path laws may be images of paths on different lattices at each n.
No absolute continuity or finite entropy is assumed for the limiting pair. -/
theorem path_entropy_liminf {ι : Type*} {l : Filter ι} [l.NeBot]
    {S Ω : ι → Type*} [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (Ω i)]
    (init μ : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (init i)]
    [∀ i, IsProbabilityMeasure (μ i)] (h : ∀ i, init i ≪ μ i)
    (K : ∀ i, S i → Measure (Ω i)) [∀ i x, IsProbabilityMeasure (K i x)]
    (hk : ∀ i, Measurable (K i)) (Y : ∀ i, Ω i → S i) (hy : ∀ i, Measurable (Y i))
    (h0 : ∀ i x, ∀ᵐ w ∂K i x, Y i w = x)
    (X : ∀ i, Ω i → E) (hx : ∀ i, Measurable (X i))
    {P Q : ι → ProbabilityMeasure E} {p q : ProbabilityMeasure E}
    (hP : ∀ i, (P i : Measure E) = ((init i).bind (K i)).map (X i))
    (hQ : ∀ i, (Q i : Measure E) = ((μ i).bind (K i)).map (X i))
    (hp : Tendsto P l (𝓝 p)) (hq : Tendsto Q l (𝓝 q)) :
    klDiv (p : Measure E) q ≤ liminf (fun i => klDiv (init i) (μ i)) l := by
  refine (weak_entropy_liminf hp hq).trans (liminf_le_liminf (Eventually.of_forall ?_))
  intro i
  haveI : IsProbabilityMeasure ((init i).bind (K i)) :=
    isProbabilityMeasure_bind (hk i).aemeasurable (ae_of_all _ fun _ => inferInstance)
  haveI : IsProbabilityMeasure ((μ i).bind (K i)) :=
    isProbabilityMeasure_bind (hk i).aemeasurable (ae_of_all _ fun _ => inferInstance)
  rw [hP i, hQ i, ← (path_entropy (h i) (hk i) (hy i) (h0 i)).2]
  exact entropy_map_le (hx i)

end Kawasaki
