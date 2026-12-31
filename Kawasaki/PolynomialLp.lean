import Kawasaki.PolynomialMean

/-! The same convergence in extended Lᵖ norms, ready for use with the iterated upper limit. -/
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

theorem WeakLimit.polynomial_elp [SecondCountableTopology D] (h : WeakLimit μ X P Y)
    (hm : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ n, (∫ w, ‖X n w‖^k ∂μ n) ≤ C)
    (hc : Continuous f) (hB : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B * (1+‖x‖)^m) (hp : 0 < p)
    (hi : MemLp f (ENNReal.ofReal p) (P.map Y)) :
    Tendsto (fun n => eLpNorm (f ∘ X n) (ENNReal.ofReal p) (μ n)) atTop
      (𝓝 (eLpNorm f (ENNReal.ofReal p) (P.map Y))) := by
  have hn (n : ℕ) : MemLp (f ∘ X n) (ENNReal.ofReal p) (μ n) := by
    have hz : Integrable (f ∘ X n) (μ n) := Integrable.of_finite
    obtain ⟨B,hB⟩ := (Set.finite_range fun w => ‖(f ∘ X n) w‖).bddAbove
    exact MemLp.of_bound hz.aestronglyMeasurable B (ae_of_all _ fun w => hB (mem_range_self w))
  have hl := h.polynomial_mean hm hc hB hf hp.le
  have ht := ENNReal.tendsto_ofReal (hl.rpow_const (p := p⁻¹) (.inr (by positivity)))
  have he : (∫ x, ‖f x‖^p ∂P.map Y) = ∫ w, ‖f (Y w)‖^p ∂P :=
    integral_map h.limit.aemeasurable (hc.norm.rpow_const (fun _ => .inr hp.le)).aestronglyMeasurable
  rw [← ofReal_lpNorm hi,lpNorm_eq_integral_norm_rpow_toReal
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hi.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le,he]
  apply ht.congr
  intro n
  rw [← ofReal_lpNorm (hn n),lpNorm_eq_integral_norm_rpow_toReal
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top (hn n).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  rfl

end Kawasaki

