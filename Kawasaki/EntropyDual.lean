import Kawasaki.Entropy

/-! §8. A bounded measurable dual formula for relative entropy, including singular
and infinite entropy pairs. We use the equivalent unnormalised exponential tests. -/
open MeasureTheory InformationTheory Set Real Filter
open scoped ENNReal Topology
noncomputable section
namespace Kawasaki

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def entropyScore (P Q : Measure Ω) (f : Ω → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∫ x, f x ∂P) + 1 - ∫ x, exp (f x) ∂Q)

theorem bounded_integrable {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {M : ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) :
    Integrable f μ ∧ Integrable (fun x => exp (f x)) μ := by
  constructor
  · exact Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun x => by
      simpa using hb x)
  · refine Integrable.of_bound hf.exp.aestronglyMeasurable (exp M) ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans (hb x))

theorem entropyScore_le {f : Ω → ℝ} {M : ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ M) :
    entropyScore P Q f ≤ klDiv P Q := by
  by_cases h : klDiv P Q = ∞
  · rw [h]; exact le_top
  have hp := (bounded_integrable (μ := P) hf hb).1
  have hq := (bounded_integrable (μ := Q) hf hb).2
  apply (ENNReal.ofReal_le_iff_le_toReal h).mpr
  linarith [entropy_test h hp hq, log_le_sub_one_of_pos (integral_exp_pos hq)]

private theorem ac_of_bounded_scores {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ f : Ω → ℝ, Measurable f → ∀ M, (∀ x, |f x| ≤ M) → entropyScore P Q f ≤ C) :
    P ≪ Q := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hq
  by_contra hp
  have hpos : 0 < P.real s := ENNReal.toReal_pos hp (measure_ne_top _ _)
  let a := (C.toReal + 1) / P.real s
  let f := s.indicator (fun _ => a)
  have hb : ∀ x, |f x| ≤ |a| := fun x => by
    by_cases hx : x ∈ s <;> simp [f,hx]
  have hle := (ENNReal.ofReal_le_iff_le_toReal hC).mp
    (h f (measurable_const.indicator hs) _ hb)
  have hf : (fun x => exp (f x)) =ᵐ[Q] (fun _ => 1) := by
    filter_upwards [ae_iff.mpr (show Q {x | ¬x ∉ s} = 0 by simpa using hq)]
      with x hx
    simp [f, hx]
  rw [integral_congr_ae hf, integral_const, probReal_univ, smul_eq_mul, one_mul,
    show (∫ x, f x ∂P) = P.real s * a by
      rw [show f = s.indicator (fun _ => a) from rfl, integral_indicator hs,
        setIntegral_const, smul_eq_mul]] at hle
  have heq : P.real s * a = C.toReal + 1 := by
    unfold a
    field_simp
  linarith

/-- Truncate to zero off the log window. At density zero we need the value -n. -/
def testLog (n : ℕ) (r : ℝ) : ℝ :=
  if r = 0 then -(n : ℝ) else if |log r| ≤ n then log r else 0

theorem testLog_bound (n : ℕ) (r : ℝ) : |testLog n r| ≤ n := by
  unfold testLog
  split
  · simp
  · split
    · assumption
    · simp

private theorem testLog_nn (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ r * testLog n r + 1 - exp (testLog n r) := by
  unfold testLog
  split
  next h => simp [h]
  next h =>
    split
    · rw [exp_log (lt_of_le_of_ne hr (Ne.symm h))]
      exact klFun_nonneg hr
    · simp

private theorem testLog_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => r * testLog n r + 1 - exp (testLog n r))
      atTop (𝓝 (klFun r)) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    have hh := tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [testLog, klFun_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (1:ℝ))).sub hh
  · apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
      (eventually_ge_atTop |log r|)] with n hn
    simp [testLog, h.ne', hn, exp_log h, klFun]

theorem entropy_le_of_scores {C : ℝ≥0∞}
    (h : ∀ f : Ω → ℝ, Measurable f → ∀ M, (∀ x, |f x| ≤ M) → entropyScore P Q f ≤ C) :
    klDiv P Q ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  have ha := ac_of_bounded_scores hC h
  let r (x : Ω) := (P.rnDeriv Q x).toReal
  let f (n : ℕ) (x : Ω) := testLog n (r x)
  let g (n : ℕ) (x : Ω) := r x * f n x + 1 - exp (f n x)
  have hr : Measurable r := (P.measurable_rnDeriv Q).ennreal_toReal
  have hf (n) : Measurable (f n) := by
    unfold f testLog
    exact Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const
      (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hr.log) measurable_const) hr.log measurable_const)
  have hg (n) : Measurable (fun x => ENNReal.ofReal (g n x)) :=
    (((hr.mul (hf n)).add_const 1).sub (hf n).exp).ennreal_ofReal
  have hbound (n) : (∫⁻ x, ENNReal.ofReal (g n x) ∂Q) ≤ C := by
    have hb : ∀ x, |f n x| ≤ n := fun _ => testLog_bound n _
    have hp := (bounded_integrable (μ := P) (hf n) hb).1
    have hq := (bounded_integrable (μ := Q) (hf n) hb).2
    have hi : Integrable (fun x => r x * f n x) Q :=
      (integrable_rnDeriv_smul_iff ha).mpr hp
    have hgi : Integrable (g n) Q := (hi.add (integrable_const 1)).sub hq
    have hgn : 0 ≤ᶠ[ae Q] g n := ae_of_all _ fun _ => testLog_nn n ENNReal.toReal_nonneg
    rw [← ofReal_integral_eq_lintegral_ofReal hgi hgn]
    have he : (∫ x, r x * f n x ∂Q) = ∫ x, f n x ∂P :=
      integral_rnDeriv_smul (f := f n) ha
    have hplus : Integrable (fun x => r x * f n x + 1) Q := hi.add (integrable_const 1)
    unfold g
    rw [integral_sub hplus hq, integral_add hi (integrable_const 1),
      he, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact h _ (hf n) _ hb
  rw [klDiv_eq_lintegral_klFun, if_pos ha]
  have hlim (x) : (liminf (fun n => ENNReal.ofReal (g n x)) atTop) =
      ENNReal.ofReal (klFun (r x)) :=
    (ENNReal.tendsto_ofReal (testLog_limit (r := r x) ENNReal.toReal_nonneg)).liminf_eq
  calc
    _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (g n x)) atTop ∂Q :=
      lintegral_congr fun x => (hlim x).symm
    _ ≤ _ := (lintegral_liminf_le hg).trans
      ((liminf_le_limsup).trans (limsup_le_of_le (h := Eventually.of_forall hbound)))

/-- Entropy does not increase under an arbitrary measurable field or evaluation map. -/
theorem entropy_map_le {E : Type*} [MeasurableSpace E] {X : Ω → E} (hx : Measurable X) :
    klDiv (P.map X) (Q.map X) ≤ klDiv P Q := by
  haveI : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hx.aemeasurable
  haveI : IsProbabilityMeasure (Q.map X) := Measure.isProbabilityMeasure_map hx.aemeasurable
  apply entropy_le_of_scores
  intro f hf M hb
  unfold entropyScore
  rw [integral_map hx.aemeasurable hf.aestronglyMeasurable,
    integral_map hx.aemeasurable hf.exp.aestronglyMeasurable]
  exact entropyScore_le (hf.comp hx) (fun w => hb (X w))

end Kawasaki
