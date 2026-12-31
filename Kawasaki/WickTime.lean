import Kawasaki.SharedWick
import Kawasaki.SobolevEmbedding

/-! Space-time convergence and Sobolev moments for the Wick maps.
All statements use only stationarity of the individual marginals. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω E L : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace L]
    {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure E}
    {τ : Measure L} [IsFiniteMeasure τ] {X : Ω × L → E}

theorem marginal_integral (hx : Measurable X) (h : ∀ᵐ t ∂τ, P.map (fun w => X (w,t)) = μ)
    {f : E → ℝ} (hf : Measurable f) (hi : Integrable f μ) :
    Integrable (f ∘ X) (P.prod τ) ∧
      (∫ w, ∫ t, f (X (w,t)) ∂τ ∂P) = τ.real Set.univ * ∫ x, f x ∂μ := by
  have he {g : E → ℝ} (hg : Measurable g) :
      ∀ᵐ r ∂τ, (∫ w, g (X (w,r)) ∂P) = ∫ x, g x ∂μ := by
    filter_upwards [h] with r hr
    rw [← hr]
    exact (integral_map (hx.comp (measurable_prodMk_right (y := r))).aemeasurable
      hg.aestronglyMeasurable).symm
  have hj : Integrable (f ∘ X) (P.prod τ) := by
    rw [integrable_prod_iff' (hf.comp hx).aestronglyMeasurable]
    constructor
    · filter_upwards [h] with r hr
      have hp : MeasurePreserving (fun w => X (w,r)) P μ := ⟨hx.comp measurable_prodMk_right,hr⟩
      exact (hp.integrable_comp hi.aestronglyMeasurable).mpr hi
    · exact (integrable_const (∫ x, ‖f x‖ ∂μ)).congr ((he hf.norm).mono fun _ h => h.symm)
  refine ⟨hj,?_⟩
  rw [integral_integral_swap (show Integrable (Function.uncurry fun w t => f (X (w,t)))
    (P.prod τ) from hj),integral_congr_ae (he hf),integral_const,smul_eq_mul]

variable {ρ : Plane → ℝ} {h : Cutoff ρ} {s a D : ℝ} {r : ℕ}

omit [IsFiniteMeasure P] in
theorem AllLp.sobolev {U : Ω → Little h s} (hu : AllLp P U) (hm : Measurable U) (ha : a < s) :
    Integrable (fun x => ∑' k, sobTerm a (coeff h s (U x)) k) P := by
  have he (x) : ‖intoSob h ha (U x)‖^2 = ∑' k, sobTerm a (coeff h s (U x)) k :=
    sobScaled_norm (by rfl)
  have hi : AllLp P (fun x => ‖intoSob h ha (U x)‖) := by
    apply hu.mono ((intoSob_cont h ha).norm.measurable.comp hm).aestronglyMeasurable (C := √(sobCost a s))
    intro x
    simp only [Function.comp_apply,norm_norm]
    apply le_of_sq_le_sq _ (by positivity)
    rw [he,mul_pow,Real.sq_sqrt (sobCost_nonneg _ _)]
    exact ((little_bound _ _ _).sobolev h ha).2
  simp_rw [← he]
  exact (hi 2 (by norm_num)).integrable_sq

namespace WickVersion
variable {ν : Measure (Little h s)} [IsFiniteMeasure ν] {W : Little h s → Little h a}
    (hw : WickVersion ν D r W)
include hw

omit [IsFiniteMeasure ν] in
theorem progressive {𝓕 : Filtration ℝ ‹MeasurableSpace Ω›} {Y : ℝ → Ω → Little h s}
    (hy : StronglyAdapted 𝓕 Y) (hc : ∀ w, Continuous (fun t => Y t w)) :
    ProgMeasurable 𝓕 (fun t w => W (Y t w)) :=
  fun t => (hw.meas.comp ((hy.progMeasurable_of_continuous hc) t).measurable).stronglyMeasurable

theorem time (hu : AllLp ν (fun x => x)) {Y : Ω × L → Little h s} (hy : Measurable Y)
    (hl : ∀ᵐ t ∂τ, P.map (fun w => Y (w,t)) = ν) {p : ℝ} (hp : 1 ≤ p) :
    (∀ J, Integrable (fun y => ‖wickField h s a D r J (Y y)-W (Y y)‖^p) (P.prod τ)) ∧
    Tendsto (fun J => ∫ w, ∫ t, ‖wickField h s a D r J (Y (w,t)) - W (Y (w,t))‖^p ∂τ ∂P)
      atTop (𝓝 0) := by
  have he (J : ℕ) := marginal_integral hy hl
    (((wickField_cont h s a D r J).measurable.sub hw.meas).norm.pow_const p)
    (((hu.wickField measurable_id a D r J).sub hw.moments).norm_rpow (zero_le_one.trans hp))
  refine ⟨fun J => (he J).1,?_⟩
  have ht := (hw.conv p hp).const_mul (τ.real Set.univ)
  rw [mul_zero] at ht
  exact ht.congr' (Eventually.of_forall fun J => (he J).2.symm)

end WickVersion
end Kawasaki
