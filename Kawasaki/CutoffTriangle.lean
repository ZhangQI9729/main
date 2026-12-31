import Kawasaki.PolynomialLp

/-! Pass from the integer approximation estimate to all real radii without interchanging the two limits. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] [∀ n, Finite (Ω n)]
    [∀ n, MeasurableSingletonClass (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {W : Type} [MeasurableSpace W] {P : Measure W}
    [IsProbabilityMeasure P] {E D : Type} [NormedAddCommGroup E] [NormedAddCommGroup D]
    [MeasurableSpace E] [BorelSpace E] {X : ∀ n, Ω n → E} {Y : W → E}
    {f : E → D} {B p : ℝ} {m k : ℕ}

omit [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] in
theorem cutoff_triangle {A : ∀ n, Ω n → D} {f : ℕ → E → D} {g : ℝ → E → D}
    {q : ℝ≥0∞} {u : ℕ → ℝ → ℝ≥0∞} (hq : 1 ≤ q)
    (hn : Tendsto (fun i => limsup (fun n => eLpNorm (A n - f i ∘ X n) q (μ n)) atTop)
      atTop (𝓝 0))
    (hl : ∀ i R, Tendsto (fun n => eLpNorm ((f i - g R) ∘ X n) q (μ n))
      atTop (𝓝 (u i R)))
    (hd : Tendsto (fun R => u ⌊R⌋₊ R) atTop (𝓝 0)) :
    Tendsto (fun R => limsup (fun n => eLpNorm (A n - g R ∘ X n) q (μ n)) atTop)
      atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hpos := ENNReal.half_pos hε.ne'
  filter_upwards [(hn.comp tendsto_nat_floor_atTop).eventually (gt_mem_nhds hpos),
    hd.eventually (gt_mem_nhds hpos)] with R h₁ h₂
  apply limsup_le_of_le (h := ?_)
  filter_upwards [eventually_lt_of_limsup_lt h₁,(hl ⌊R⌋₊ R).eventually (gt_mem_nhds h₂)]
    with n hn' hl'
  have he : A n - g R ∘ X n = (A n - f ⌊R⌋₊ ∘ X n) + (f ⌊R⌋₊ - g R) ∘ X n := by
    funext w
    simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply,sub_add_sub_cancel]
  rw [he]
  exact (eLpNorm_add_le (Integrable.of_finite.aestronglyMeasurable)
    (Integrable.of_finite.aestronglyMeasurable) hq).trans
    ((add_le_add hn'.le hl'.le).trans_eq (ENNReal.add_halves _))

end Kawasaki

