import Kawasaki.TimeLp

/-! e:solutionwick in Bochner time spaces, in particular p = 8.
The time measure may be restricted Lebesgue measure on any compact interval. -/
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω L E : Type*} [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {τ : Measure L} [IsFiniteMeasure τ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure E} [IsFiniteMeasure μ]

theorem marginal_path_lp {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] {X : Ω × L → E}
    (hp : p ≠ ∞) (hx : Measurable X) (hl : ∀ᵐ t ∂τ, P.map (fun w => X (w,t)) = μ)
    {f : E → G} (hf : Measurable f) (hi : AllLp μ f) :
    ∀ᵐ w ∂P, MemLp (fun t => f (X (w,t))) p τ := by
  have hj := marginal_integral hx hl (hf.norm.pow_const p.toReal)
    (hi.norm_rpow ENNReal.toReal_nonneg)
  filter_upwards [hj.1.prod_right_ae] with w hw
  have hm : Measurable (fun t => f (X (w,t))) := hf.comp (hx.comp measurable_prodMk_left)
  exact (integrable_norm_rpow_iff hm.aestronglyMeasurable (zero_lt_one.trans_le Fact.out).ne' hp).mp hw

variable {ρ : Plane → ℝ} {h : Cutoff ρ} {s a D : ℝ} {r : ℕ}
    {ν : Measure (Little h s)} [IsFiniteMeasure ν] {W : Little h s → Little h a}

theorem WickVersion.spacetime (hw : WickVersion ν D r W) (hu : AllLp ν (fun x => x))
    {Y : Ω × L → Little h s} (hy : Measurable Y)
    (hl : ∀ᵐ t ∂τ, P.map (fun w => Y (w,t)) = ν) (hp : p ≠ ∞) :
    (∀ᵐ w ∂P, MemLp (fun t => W (Y (w,t))) p τ) ∧
    TendstoInMeasure P (fun J => asTimeLp τ p (wickField h s a D r J ∘ Y))
      atTop (asTimeLp τ p (W ∘ Y)) := by
  have hp' : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp (show 1 ≤ p from Fact.out)
  obtain ⟨hi,ht⟩ := hw.time hu hy hl hp'
  have hg := marginal_path_lp hp hy hl hw.meas hw.moments
  exact ⟨hg,to_timeLp_probability hp (fun J =>
    marginal_path_lp hp hy hl (wickField_cont h s a D r J).measurable
      (hu.wickField measurable_id _ _ _ _)) hg hi ht⟩

end Kawasaki
