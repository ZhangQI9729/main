import Kawasaki.TimePeak

/-! One-time stationarity transfers L¹ convergence to uniform
convergence in expectation of integrated observables. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsFiniteMeasure P] {μ : Measure E} {X : Ω × ℝ → E} {T : ℝ}

theorem stationary_peak (hT : 0 ≤ T) (hx : Measurable X)
    (h : ∀ t ∈ Set.Icc 0 T, P.map (fun w => X (w,t)) = μ)
    {f : E → ℝ} (hf : Measurable f) (hi : Integrable f μ) :
    Integrable (peak (primitive (f ∘ X)) 0 T) P ∧
    0 ≤ (∫ w, peak (primitive (f ∘ X)) 0 T w ∂P) ∧
    (∫ w, peak (primitive (f ∘ X)) 0 T w ∂P) ≤ T * ∫ x, |f x| ∂μ := by
  have he (r : ℝ) (hr : r ∈ Set.Ioc 0 T) :
      (∫ w, |(f ∘ X) (w,r)| ∂P) = ∫ x, |f x| ∂μ := by
    rw [← h r (Set.Ioc_subset_Icc_self hr)]
    exact (integral_map (hx.comp (measurable_prodMk_right (y := r))).aemeasurable
      (continuous_abs.measurable.comp hf).aestronglyMeasurable).symm
  have hj : Integrable (f ∘ X) (P.prod (volume.restrict (Set.Ioc 0 T))) := by
    rw [integrable_prod_iff' (hf.comp hx).aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hp : MeasurePreserving (fun w => X (w,r)) P μ :=
        ⟨hx.comp measurable_prodMk_right,h r (Set.Ioc_subset_Icc_self hr)⟩
      exact (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
    · apply (integrable_const (∫ x, |f x| ∂μ)).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      simp only [Real.norm_eq_abs]; exact (he _ hr).symm
  obtain ⟨h1,h2,h3⟩ := time_peak hT (hf.comp hx) hj
  refine ⟨h1,h2,h3.trans_eq ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc he,← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero]

theorem stationary_peak_limit (hT : 0 ≤ T) (hx : Measurable X)
    (h : ∀ t ∈ Set.Icc 0 T, P.map (fun w => X (w,t)) = μ)
    {f : ℕ → E → ℝ} (hf : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (f n) μ)
    (hl : Tendsto (fun n => ∫ x, |f n x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, peak (primitive (f n ∘ X)) 0 T w ∂P) atTop (𝓝 0) := by
  have ht := hl.const_mul T
  rw [mul_zero] at ht
  exact squeeze_zero (fun n => (stationary_peak hT hx h (hf n) (hi n)).2.1)
    (fun n => (stationary_peak hT hx h (hf n) (hi n)).2.2) ht

end Kawasaki
