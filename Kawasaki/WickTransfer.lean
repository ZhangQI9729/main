import Kawasaki.BorelVersions
import Kawasaki.Hermite
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-! §§4,7. Uniqueness of Wick versions and transfer of cutoff errors.
All inputs on Gaussian convergence, density moments and one-time laws are explicit. -/
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki

variable {E V Ω T : Type*} [MeasurableSpace E] [MetricSpace V]
  {μ Γ : Measure E}

/-- Lemma l:wick-agreement, for arbitrary common cutoffs and arbitrary order. -/
theorem wick_agreement {W : ℕ → E → V} {Wμ WΓ : E → V}
    (hac : μ ≪ Γ) (hμ : TendstoInMeasure μ W atTop Wμ)
    (hΓ : TendstoInMeasure Γ W atTop WΓ) : Wμ =ᵐ[μ] WΓ := by
  obtain ⟨u, hu, h₁⟩ := hΓ.exists_seq_tendsto_ae
  obtain ⟨v, hv, h₂⟩ := (hμ.comp hu.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hac.ae_le h₁, h₂] with x hx hy
  exact tendsto_nhds_unique hy (hx.comp hv.tendsto_atTop)

theorem inMeasure_of_ac [IsFiniteMeasure μ] {W : ℕ → E → V} {WΓ : E → V}
    (hac : μ ≪ Γ) (hm : ∀ n, AEStronglyMeasurable (W n) μ)
    (hΓ : TendstoInMeasure Γ W atTop WΓ) : TendstoInMeasure μ W atTop WΓ := by
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).mpr
  intro u hu
  obtain ⟨v, hv, h⟩ := (hΓ.comp hu.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨v, hv, hac.ae_le h⟩

/-- Cauchy–Schwarz under the change of measure, including the case of a vanishing
second moment. The chosen normalization is the integral of the error, without roots. -/
theorem density_error {f : E → ℝ≥0∞} (hf : Measurable f)
    (hf₂ : (∫⁻ x, f x ^ 2 ∂Γ) ≠ ∞)
    {R : ℕ → E → ℝ≥0∞} (hR : ∀ n, Measurable (R n))
    (h : Tendsto (fun n => ∫⁻ x, R n x ^ 2 ∂Γ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, R n x ∂Γ.withDensity f) atTop (𝓝 0) := by
  have ht := ENNReal.Tendsto.const_mul (h.ennrpow_const (1 / 2))
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (y := 1 / 2) (by norm_num) hf₂))
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le _) (fun n => ?_)
  rw [lintegral_withDensity_eq_lintegral_mul Γ hf (hR n)]
  simpa only [ENNReal.rpow_two] using ENNReal.lintegral_mul_le_Lp_mul_Lq Γ
    Real.HolderConjugate.two_two hf.aemeasurable (hR n).aemeasurable

variable [MeasurableSpace Ω] [MeasurableSpace T]
  {P : Measure Ω} {τ : Measure T} [SFinite P] [IsFiniteMeasure τ]
  {X : Ω × T → E}

/-- Stationarity of one-time laws suffices for this integrated identity. -/
theorem stationary_integral (τ : Measure T) [IsFiniteMeasure τ]
    (hX : Measurable X) (hlaw : ∀ t, P.map (fun ω => X (ω,t)) = μ)
    {R : E → ℝ≥0∞} (hR : Measurable R) :
    (∫⁻ z, R (X z) ∂P.prod τ) = (∫⁻ x, R x ∂μ) * τ Set.univ := by
  rw [lintegral_prod_symm (fun z => R (X z)) (hR.comp hX).aemeasurable]
  have ha (t : T) : (∫⁻ ω, R (X (ω,t)) ∂P) = ∫⁻ x, R x ∂μ := by
    rw [← hlaw t]
    exact (lintegral_map hR (show Measurable (fun ω => X (ω,t)) from
      hX.comp measurable_prodMk_right)).symm
  simp_rw [ha, lintegral_const]

theorem stationary_error (τ : Measure T) [IsFiniteMeasure τ]
    (hX : Measurable X) (hlaw : ∀ t, P.map (fun ω => X (ω,t)) = μ)
    {R : ℕ → E → ℝ≥0∞} (hR : ∀ n, Measurable (R n))
    (h : Tendsto (fun n => ∫⁻ x, R n x ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z, R n (X z) ∂P.prod τ) atTop (𝓝 0) := by
  simp_rw [fun n => stationary_integral τ hX hlaw (hR n)]
  simpa only [zero_mul] using ENNReal.Tendsto.mul_const h
    (Or.inr (measure_ne_top τ Set.univ))

/-- l:gibbs-integrability (ii), with the density bound in (i) and the Gaussian
cutoff estimate as inputs. Applies separately to both families of cutoffs. -/
theorem wick_eighth_moment [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {f : E → ℝ≥0∞} (hf : Measurable f) (hf₂ : (∫⁻ x, f x ^ 2 ∂Γ) ≠ ∞)
    (hμ : μ = Γ.withDensity f)
    (hX : Measurable X) (hlaw : ∀ t, P.map (fun ω => X (ω,t)) = μ)
    {W : ℕ → E → V} {WΓ : E → V} (hW : ∀ n, Measurable (W n)) (hWΓ : Measurable WΓ)
    (h : Tendsto (fun n => ∫⁻ x, edist (W n x) (WΓ x) ^ 16 ∂Γ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, edist (W n x) (WΓ x) ^ 8 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫⁻ z, edist (W n (X z)) (WΓ (X z)) ^ 8 ∂P.prod τ) atTop (𝓝 0) := by
  let R (n : ℕ) (x : E) := edist (W n x) (WΓ x) ^ 8
  have hm (n) : Measurable (R n) := ((hW n).edist hWΓ).pow_const _
  have hu : Tendsto (fun n => ∫⁻ x, R n x ∂μ) atTop (𝓝 0) := by
    rw [hμ]
    apply density_error hf hf₂ hm
    simpa only [R, ← pow_mul] using h
  exact ⟨hu, stationary_error τ hX hlaw hm hu⟩

end Kawasaki

