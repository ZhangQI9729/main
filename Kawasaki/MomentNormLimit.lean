import Kawasaki.GibbsCutoffs

/-! Moment convergence as convergence of extended Lᵖ norms, for every finite real p ≥ 1. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω E W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    [NormedAddCommGroup E] {P : Measure W} [IsFiniteMeasure P]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → E} {Y : Ω → E} {p : ℝ}

omit [IsFiniteMeasure μ] in
theorem MomentLimit.elp (h : MomentLimit μ X Y) (hx : ∀ n, AllLp μ (X n)) (hy : AllLp μ Y)
    (hp : 1 ≤ p) :
    Tendsto (fun n => eLpNorm (X n - Y) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have hp' := zero_lt_one.trans_le hp
  have hl := (h p hp).rpow_const (p := p⁻¹) (Or.inr (by positivity))
  rw [Real.zero_rpow (by positivity : p⁻¹ ≠ 0)] at hl
  simpa only [ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal hl).congr (fun n => by
    have hi : MemLp (X n - Y) (ENNReal.ofReal p) μ :=
      ((hx n).sub hy) _ ENNReal.ofReal_ne_top
    rw [← ofReal_lpNorm hi,lpNorm_eq_integral_norm_rpow_toReal
      (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top hi.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp'.le]
    rfl)

theorem AllLp.time [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {L : Type} [MeasurableSpace L] {τ : Measure L} [IsFiniteMeasure τ]
    {U : W × L → Ω} (h : AllLp μ Y) (hm : Measurable Y) (hu : Measurable U)
    (hl : ∀ᵐ t ∂τ, P.map (fun w => U (w,t)) = μ) :
    AllLp (P.prod τ) (Y ∘ U) := by
  apply AllLp.of_pow (hm.comp hu).aestronglyMeasurable
  intro n
  have hi := h.norm_rpow (Nat.cast_nonneg n)
  simp only [Real.rpow_natCast] at hi
  exact (marginal_integral hu hl (hm.norm.pow_const n) hi).1

end Kawasaki

