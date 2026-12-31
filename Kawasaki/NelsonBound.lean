import Kawasaki.NelsonSeries

/-! Nelson's argument with clipped exponentials. At level n, if
both energy errors are at most one then clipping is inactive. -/
open MeasureTheory Filter Set Real
open scoped ENNReal Topology
noncomputable section
namespace Kawasaki.Nelson
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B C : ℝ} {V : Ω → ℝ} {U W : ℕ → Ω → ℝ}

structure Remainder (P : Measure Ω) (U : ℕ → Ω → ℝ) (B : ℝ) : Prop where
  pos : 0 < B
  finite : ∀ n, Integrable (fun x => U n x ^ (2*order n)) P
  moment : ∀ n, (∫ x, U n x ^ (2*order n) ∂P) ≤ error B n

def clipped (C : ℝ) (V : Ω → ℝ) (n : ℕ) (x : Ω) := exp (min (V x) (cap C n))

theorem clip_finite (hv : Measurable V) (C : ℝ) (n : ℕ) : Integrable (clipped C V n) P := by
  apply (integrable_const (exp (cap C n))).mono'
    (hv.min measurable_const).exp.aestronglyMeasurable
  filter_upwards with x
  change ‖clipped C V n x‖ ≤ _
  rw [clipped,Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr (min_le_right _ _)

omit [MeasurableSpace Ω] in
theorem clip_step (h : ∀ n x, |U n x| ≤ 1 → |W n x| ≤ 1 → V x ≤ cap C n)
    (n : ℕ) (x : Ω) :
    clipped C V (n+1) x ≤ clipped C V n x +
      exp (cap C (n+1)) * (U n x ^ (2*order n) + W n x ^ (2*order n)) := by
  have hu := (even_two_mul (order n)).pow_nonneg (U n x)
  have hw := (even_two_mul (order n)).pow_nonneg (W n x)
  by_cases hv : V x ≤ cap C n
  · unfold clipped
    rw [min_eq_left hv]
    exact (exp_le_exp.mpr (min_le_left _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (add_nonneg hu hw)))
  have hh : 1 ≤ U n x ^ (2*order n) + W n x ^ (2*order n) := by
    by_cases h₁ : |U n x| ≤ 1
    · rw [← (even_two_mul _).pow_abs (W n x)]
      exact (one_le_pow₀ (le_of_not_ge (mt (h n x h₁) hv))).trans (le_add_of_nonneg_left hu)
    rw [← (even_two_mul _).pow_abs (U n x)]
    exact (one_le_pow₀ (le_of_not_ge h₁)).trans (le_add_of_nonneg_right hw)
  exact (exp_le_exp.mpr (min_le_right (V x) (cap C (n+1)))).trans
    ((le_mul_of_one_le_right (exp_pos _).le hh).trans (le_add_of_nonneg_left (exp_pos _).le))

variable {B' : ℝ}
theorem integrable_exp (hv : Measurable V) (hC : 0 < C) (hu : Remainder P U B)
    (hw : Remainder P W B') (h : ∀ n x, |U n x| ≤ 1 → |W n x| ≤ 1 → V x ≤ cap C n) :
    Integrable (fun x => exp (V x)) P := by
  let g := fun n => cost B C n + cost B' C n
  have hs : Summable g := (cost_sum hu.pos hC).add (cost_sum hw.pos hC)
  have h₁ (n : ℕ) : (∫ x, clipped C V n x ∂P) ≤
      (∫ x, clipped C V 0 x ∂P) + ∑ i ∈ Finset.range n, g i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hf : Integrable (fun x => U n x^(2*order n) + W n x^(2*order n)) P := (hu.finite n).add (hw.finite n)
      apply (integral_mono (clip_finite hv _ _)
        ((clip_finite hv C n).add (hf.const_mul (exp (cap C (n+1))))) (clip_step h n)).trans
      simp only [Pi.add_apply] 
      rw [integral_add (clip_finite hv _ _) (hf.const_mul _),integral_const_mul,
        integral_add (hu.finite _) (hw.finite _),Finset.sum_range_succ,← add_assoc]
      apply add_le_add ih
      unfold g cost
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add (hu.moment _) (hw.moment _)) (exp_pos _).le
  have hfull (x : Ω) : Tendsto (fun n => clipped C V n x) atTop (𝓝 (exp (V x))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(cap_top hC).eventually (eventually_ge_atTop (V x))] with n hn
    rw [clipped,min_eq_left hn]
  exact (fatou_moment (f := clipped C V) (fun n => (hv.min measurable_const).exp)
    (fun _ _ => (exp_pos _).le) (clip_finite hv C)
    (Eventually.of_forall fun n => (h₁ n).trans (add_le_add le_rfl (hs.sum_le_tsum _
      fun _ _ => add_nonneg (cost_nonneg _ _ _) (cost_nonneg _ _ _))))
    hv.exp (ae_of_all _ hfull)).1

end Kawasaki.Nelson
