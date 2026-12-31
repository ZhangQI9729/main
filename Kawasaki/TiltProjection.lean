import Kawasaki.TiltMass

/-! The normalized density limit has all the required finite-dimensional
laws. Fatou gives domination and the mass identity gives equality. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Quadratic
variable {ι Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r v w p q C c : ℝ} {a d ν A M : ℝ}
variable {u : ι → ℝ} {S : Finset ι}

theorem projection_limit {D : Type} [MeasurableSpace D] {Q : Measure D}
    [IsProbabilityMeasure Q] {F : Ω → D} (hF : Measurable F)
    {f : ℕ → Ω → ℝ≥0∞} {g : Ω → ℝ≥0∞} (hm : ∀ n, Measurable (f n))
    (hg : IsProbabilityMeasure (P.withDensity g))
    (hl : ∀ᵐ x ∂P, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (he : ∀ᶠ n in atTop, (P.withDensity (f n)).map F = Q) :
    (P.withDensity g).map F = Q := by
  haveI := hg
  haveI := Measure.isProbabilityMeasure_map (μ := P.withDensity g) hF.aemeasurable
  apply Measure.eq_of_le_of_measure_univ_eq _ (by rw [measure_univ,measure_univ])
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.map_apply hF hs,withDensity_apply _ (hF hs)]
  apply le_trans _ ((lintegral_liminf_le (μ := P.restrict (F ⁻¹' s)) hm).trans ?_)
  · exact lintegral_mono_ae ((ae_restrict_of_ae hl).mono fun x hx => hx.liminf_eq.symm.le)
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards [he] with n hn
  rw [← withDensity_apply _ (hF hs),← Measure.map_apply hF hs,hn]

def limitDensity (u : ι → ℝ) (r : ℝ) (Y : (ι → ℝ) → ℝ) (x : ι → ℝ) :=
  exp (r/2 * Y x-logZ u r)

theorem product_tilt (hs : Summable (fun i => u i^2)) (hu : ∀ i, 0 < u i)
    (hc : 0 < c) (hr : ∀ i, c ≤ 1-r*u i)
    {s : ℕ → Finset ι} (ht : Tendsto s atTop atTop)
    {Y : (ι → ℝ) → ℝ} (hy : Measurable Y)
    (hl : TendstoInMeasure (product u) (fun n => square u (s n)) atTop Y) :
    (product u).withDensity (fun x => ENNReal.ofReal (limitDensity u r Y x)) =
      product (shifted u r) := by
  obtain ⟨φ,hφ,hφ'⟩ := hl.exists_seq_tendsto_ae
  have ht' := ht.comp hφ.tendsto_atTop
  have hr' : ∀ i, r*u i < 1 := fun i => by linarith [hr i]
  have hz : Tendsto (fun n => normalizer u r (s (φ n))) atTop (𝓝 (logZ u r)) :=
    (correction_sum hs hc hr).hasSum.comp ht'
  have hlim : ∀ᵐ x ∂product u, Tendsto (fun n => likelihood u r (s (φ n)) x)
      atTop (𝓝 (limitDensity u r Y x)) :=
    hφ'.mono fun x hx => ((hx.const_mul (r/2)).sub hz).rexp
  obtain ⟨p,hp,hpr⟩ := larger_power hc hr
  obtain ⟨hi,h1⟩ := mass_limit (g := limitDensity u r Y) hp (exp_pos (logZ u (p*r)))
    (fun n => likelihood_meas u r (s (φ n))) (by unfold limitDensity; fun_prop)
    (fun _ x => (likelihood_pos _ _ _ x).le) (fun _ => exp_pos _)
    (fun _ => likelihood_integrable hu hr' _) (fun _ => likelihood_integral hu hr' _)
    (fun _ => likelihood_moment hs hu hr' (zero_le_one.trans hp.le) (half_pos hc) hpr _) hlim
  have hP : IsProbabilityMeasure ((product u).withDensity
      (fun x => ENNReal.ofReal (limitDensity u r Y x))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (exp_pos _).le),
      h1,ENNReal.ofReal_one]
  apply pi_law_ext
  intro T
  haveI := Measure.isProbabilityMeasure_map (μ := product (shifted u r))
    T.measurable_restrict.aemeasurable
  apply projection_limit T.measurable_restrict
    (fun n => (likelihood_meas u r (s (φ n))).ennreal_ofReal) hP
    (hlim.mono fun _ hx => ENNReal.tendsto_ofReal hx)
  filter_upwards [ht'.eventually (eventually_ge_atTop T)] with n hn
  exact subprojection (finite_tilt hu hr' _) hn

end Kawasaki.Quadratic
