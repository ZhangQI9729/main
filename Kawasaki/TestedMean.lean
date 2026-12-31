import Kawasaki.BoundAlgebra
import Kawasaki.WeakEntropy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Martingale.Basic

/-! Transfer of a martingale identity tested against a bounded
continuous function of the past, then against all past events. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {W : Type} [m : MeasurableSpace W]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {P : Measure W} [IsProbabilityMeasure P]
    {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ∀ n, Ω n → E} {Y : W → E} {A : ∀ n, Ω n → ℝ} {B : W → ℝ}

theorem tested_mean (h : WeakLimit μ (fun n w => (X n w,A n w)) P (fun w => (Y w,B w)))
    (hb : SecondBound μ A) {g : E → ℝ} (hg : Continuous g) (hu : ∀ x, |g x| ≤ 1) :
    Tendsto (fun n => ∫ w, g (X n w) * A n w ∂μ n) atTop (𝓝 (∫ w, g (Y w) * B w ∂P)) := by
  have hm (n) : Measurable (A n) := (h.meas n).snd
  have hm' (n) : Measurable (fun w => g (X n w)) := hg.measurable.comp (h.meas n).fst
  exact (h.continuous ((hg.comp continuous_fst).mul continuous_snd)).mean
    (hb.mul hm hm' (fun _ _ => hu _))

theorem martingale_test {M : ℝ → W → ℝ} {𝓕 : Filtration ℝ m} (h : Martingale M 𝓕 P)
    {s t : ℝ} (hst : s ≤ t) (hy : Measurable[𝓕 s] Y)
    {g : E → ℝ} (hg : Continuous g) (hu : ∀ x, |g x| ≤ 1) :
    (∫ w, g (Y w) * M s w ∂P) = ∫ w, g (Y w) * M t w ∂P := by
  let U := g ∘ Y
  have hm : StronglyMeasurable[𝓕 s] U := (hg.measurable.comp hy).stronglyMeasurable
  have hi : Integrable (U * M t) P := (h.integrable t).bdd_mul
    (hm.mono (𝓕.le s)).aestronglyMeasurable (c := 1) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]; exact hu _)
  have he := condExp_mul_of_stronglyMeasurable_left hm hi (h.integrable t)
  change _ = ∫ w, (U * M t) w ∂P
  rw [← integral_condExp (f := U * M t) (𝓕.le s)]
  apply integral_congr_ae
  filter_upwards [he,h.condExp_ae_eq hst] with w hw hw'
  rw [hw,Pi.mul_apply,hw']
  rfl

theorem test_sets {C : W → ℝ} (hy : Measurable Y)
    (hb : Integrable B P) (hc : Integrable C P)
    (he : ∀ g : E → ℝ, Continuous g → (∀ x, |g x| ≤ 1) →
      (∫ w, g (Y w) * B w ∂P) = ∫ w, g (Y w) * C w ∂P)
    {S : Set E} (hs : MeasurableSet S) :
    (∫ w in Y ⁻¹' S, B w ∂P) = ∫ w in Y ⁻¹' S, C w ∂P := by
  let f := S.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hs
  obtain ⟨g,hg,hu,ht⟩ := continuous_approx (P.map Y) hf (M := 1) (fun x => by
    by_cases hx : x ∈ S <;> simp [f,hx])
  have ht' : ∀ᵐ w ∂P, Tendsto (fun n => g n (Y w)) atTop (𝓝 (f (Y w))) :=
    ae_of_ae_map hy.aemeasurable ht
  have hl {D : W → ℝ} (hd : Integrable D P) :
      Tendsto (fun n => ∫ w, g n (Y w) * D w ∂P) atTop (𝓝 (∫ w in Y ⁻¹' S, D w ∂P)) := by
    rw [← integral_indicator (hy hs)]
    apply tendsto_integral_of_dominated_convergence (fun w => ‖D w‖)
      (fun n => (((hg n).measurable.comp hy).aestronglyMeasurable.mul hd.aestronglyMeasurable)) hd.norm
    · intro n
      apply ae_of_all
      intro w
      rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hu _ _)
    filter_upwards [ht'] with w hw
    have hfw : f (Y w) * D w = (Y ⁻¹' S).indicator D w := by
      by_cases hw' : Y w ∈ S <;> simp [f,hw']
    rw [← hfw]
    exact hw.mul_const _
  exact tendsto_nhds_unique ((hl hb).congr fun n => he _ (hg n) (hu n)) (hl hc)

end Kawasaki
