import Kawasaki.RadiusDifference

/-! Convergence of finite real moments for continuous functions of polynomial growth along finite lattice laws. -/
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

omit [MeasurableSpace E] [BorelSpace E] in
theorem growth_square (hB : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B * (1+‖x‖)^m)
    (hp : 0 ≤ p) (hk : (m:ℝ)*(p*(2:ℕ)) ≤ k) (x : E) :
    (‖f x‖^p)^2 ≤ B^(p*(2:ℕ)) * (2^k * (1+‖x‖^k)) := by
  rw [← Real.rpow_mul_natCast (norm_nonneg _)]
  refine (Real.rpow_le_rpow (norm_nonneg _) (hf x) (by positivity)).trans ?_
  rw [Real.mul_rpow hB (by positivity),← Real.rpow_natCast_mul (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Real.rpow_le_rpow_of_exponent_le (by simp) hk).trans ?_
  rw [Real.rpow_natCast]
  exact power_one_add (norm_nonneg _) _

theorem WeakLimit.polynomial_mean (h : WeakLimit μ X P Y)
    (hm : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∀ n, (∫ w, ‖X n w‖^k ∂μ n) ≤ C)
    (hc : Continuous f) (hB : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B * (1+‖x‖)^m) (hp : 0 ≤ p) :
    Tendsto (fun n => ∫ w, ‖f (X n w)‖^p ∂μ n) atTop (𝓝 (∫ w, ‖f (Y w)‖^p ∂P)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 ((m:ℝ)*(p*(2:ℕ))))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hk
  obtain ⟨C,hC⟩ := hm k (by exact_mod_cast h₁.le)
  apply (h.continuous (hc.norm.rpow_const (fun _ => .inr hp))).mean
  refine ⟨B^(p*(2:ℕ)) * (2^k * (1+C)),Eventually.of_forall fun n => ⟨Integrable.of_finite,?_⟩⟩
  refine (integral_mono Integrable.of_finite Integrable.of_finite
    (fun w => growth_square hB hf hp h₂.le (X n w))).trans ?_
  rw [integral_const_mul,integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite,
    integral_const,probReal_univ,one_smul]
  gcongr
  exact hC n

end Kawasaki

