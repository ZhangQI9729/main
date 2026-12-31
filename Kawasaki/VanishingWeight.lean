import Kawasaki.MartingaleMesh

/-! Bounded weights converging to zero almost surely can multiply
an L²-bounded array in an expectation. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
open Real
variable {g Z : ℕ → W → ℝ} {D K : ℝ}

omit [IsProbabilityMeasure P] in
theorem real_cauchy {f k : W → ℝ} (hf : MemLp f 2 P) (hk : MemLp k 2 P) :
    (∫ w, |f w| * |k w| ∂P) ≤
      √(∫ w, (f w)^2 ∂P) * √(∫ w, (k w)^2 ∂P) := by
  rw [sqrt_eq_rpow,sqrt_eq_rpow]
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all P fun w => abs_nonneg (f w)) (ae_of_all P fun w => abs_nonneg (k w))
    (by simpa using hf.abs) (by simpa using hk.abs)
  simpa only [Real.rpow_two,sq_abs] using hh

theorem vanishing_L2 (hg : ∀ n, Measurable (g n)) (hb : ∀ n w, |g n w| ≤ K)
    (ht : ∀ᵐ w ∂P, Tendsto (fun n => g n w) atTop (𝓝 0))
    (hz : ∀ n, MemLp (Z n) 2 P) (hu : ∀ n, (∫ w, (Z n w)^2 ∂P) ≤ D) :
    Tendsto (fun n => ∫ w, |g n w| * |Z n w| ∂P) atTop (𝓝 0) := by
  have hi (n) : MemLp (g n) 2 P :=
    MemLp.of_bound (hg n).aestronglyMeasurable K (ae_of_all _ fun w => hb n w)
  have he : Tendsto (fun n => ∫ w, (g n w)^2 ∂P) atTop (𝓝 0) := by
    have hl := tendsto_integral_of_dominated_convergence (fun _ => K^2)
      (F := fun n w => (g n w)^2) (f := fun _ => (0:ℝ))
      (fun n => (hg n).pow_const _ |>.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun w => by
        rw [norm_pow,Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb n w) _)
      (ht.mono fun _ hw => by simpa using hw.pow 2)
    simpa only [integral_zero] using hl
  have hl := he.sqrt.mul_const (√D)
  rw [Real.sqrt_zero,zero_mul] at hl
  refine squeeze_zero (fun _ => integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (fun n => ?_) hl
  exact (real_cauchy (hi n) (hz n)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hu n)) (Real.sqrt_nonneg _))

omit [IsProbabilityMeasure P] in
theorem vanishing_L1 (hg : ∀ n, Measurable (g n)) (hb : ∀ n w, |g n w| ≤ K)
    (ht : ∀ᵐ w ∂P, Tendsto (fun n => g n w) atTop (𝓝 0)) (hi : Integrable F P) :
    Tendsto (fun n => ∫ w, |g n w| * |F w| ∂P) atTop (𝓝 0) := by
  have hl := tendsto_integral_of_dominated_convergence (fun w => K*|F w|)
    (F := fun n w => |g n w| * |F w|) (f := fun _ => (0:ℝ))
    (fun n => (continuous_abs.measurable.comp (hg n)).aestronglyMeasurable.mul hi.abs.aestronglyMeasurable)
    (hi.abs.const_mul _)
    (fun n => ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_mul,abs_abs,abs_abs]
      exact mul_le_mul_of_nonneg_right (hb n w) (abs_nonneg _))
    (ht.mono fun w hw => by simpa using hw.abs.mul_const |F w|)
  simpa only [integral_zero] using hl

end Kawasaki
