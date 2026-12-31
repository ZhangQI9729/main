import Kawasaki.JointApproximation
import Kawasaki.Doob

/-! Uniform second moments for a sequence on varying spaces. -/
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {W : Type} [MeasurableSpace W]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {P : Measure W} [IsProbabilityMeasure P]
    {X : ∀ n, Ω n → ℝ} {Y : W → ℝ}

def SecondBound (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) :=
  ∃ C : ℝ, ∀ᶠ n in atTop, Integrable (fun w => (X n w)^2) (μ n) ∧
    (∫ w, (X n w)^2 ∂μ n) ≤ C

theorem WeakLimit.moment {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {Z : ∀ n, Ω n → E} {U : W → E} (h : WeakLimit μ Z P U) {F : E → ℝ}
    (hf : Continuous F) (hp : ∀ x, 0 ≤ F x) {C : ℝ}
    (hu : ∀ᶠ n in atTop, Integrable (fun w => F (Z n w)) (μ n) ∧ (∫ w, F (Z n w) ∂μ n) ≤ C) :
    Integrable (fun w => F (U w)) P ∧ (∫ w, F (U w) ∂P) ≤ C := by
  let G (j : ℕ) (x : E) := min (j:ℝ) (F x)
  have hc (j) : Continuous (G j) := continuous_const.min hf
  have hg (j x) : 0 ≤ G j x := le_min (Nat.cast_nonneg _) (hp x)
  have hb (j x) : ‖G j x‖ ≤ (j:ℝ) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hg j x)]
    exact min_le_left _ _
  have hi {A : Type} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]
      {f : A → E} (hm : Measurable f) (j) : Integrable (fun w => G j (f w)) ν :=
    Integrable.of_bound ((hc j).measurable.comp hm).aestronglyMeasurable _
      (Eventually.of_forall fun _ => hb j _)
  apply limit_moment (f := fun j w => G j (U w))
    (fun j => (hc j).measurable.comp h.limit) (fun _ _ => hg _ _) (hi h.limit)
  · intro j
    let A := BoundedContinuousFunction.mkOfBound ⟨G j,hc j⟩ (2*j)
      (fun x y => (dist_le_norm_add_norm _ _).trans
        (by change ‖G j x‖ + ‖G j y‖ ≤ 2*j; linarith [hb j x,hb j y]))
    apply le_of_tendsto (h.integral A)
    filter_upwards [hu] with n hn
    exact (integral_mono (hi (h.meas n) j) hn.1 (fun _ => min_le_right _ _)).trans hn.2
  intro w
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F (U w)))] with j hj
  exact (min_eq_right hj).symm

theorem WeakLimit.square (h : WeakLimit μ X P Y) (hb : SecondBound μ X) :
    Integrable (fun w => (Y w)^2) P := by
  obtain ⟨_,hc⟩ := hb
  exact (h.moment (continuous_id.pow 2) (fun _ => sq_nonneg _) hc).1

theorem square_integrable {P : Measure W} [IsFiniteMeasure P] {Y : W → ℝ}
    (hm : Measurable Y) (hi : Integrable (fun w => (Y w)^2) P) : Integrable Y P :=
  ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi).integrable (by norm_num)

end Kawasaki
