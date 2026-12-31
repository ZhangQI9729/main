import Kawasaki.MomentNormLimit
import Kawasaki.InitialExistence

/-! Transfer of convergence of all moments under stationary marginals to a probability limit in time. -/
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω E W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → E} {Y Z : Ω → E}
    {U : W × ℝ → Ω} {τ : Measure ℝ} [IsFiniteMeasure τ]

theorem MomentLimit.time_limit (h : MomentLimit μ X Y)
    (he : Y =ᵐ[μ] Z) (hx : ∀ n, Measurable (X n)) (hz : Measurable Z)
    (hn : ∀ n, AllLp μ (X n)) (hg : AllLp μ Z)
    (hm : Measurable U) (hu : ∀ᵐ t ∂τ, Q.map (fun w => U (w,t)) = μ)
    (hac : P ≪ Q) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞) :
    TendstoInMeasure P (fun n => asTimeLp τ q (X n ∘ U)) atTop (asTimeLp τ q (Z ∘ U)) := by
  have hp : 1 ≤ q.toReal := by
    simpa using ENNReal.toReal_mono hq (show 1 ≤ q from Fact.out)
  have hi (n) := marginal_integral hm hu
    (((hx n).sub hz).norm.pow_const q.toReal)
    (((hn n).sub hg).norm_rpow ENNReal.toReal_nonneg)
  apply probability_limit_ac hac
  apply to_timeLp_probability (F := fun n => X n ∘ U) (G := Z ∘ U) hq
    (fun n => marginal_path_lp hq hm hu (hx n) (hn n)) (marginal_path_lp hq hm hu hz hg)
    (fun n => (hi n).1)
  have ht := (h q.toReal hp).const_mul (τ.real Set.univ)
  rw [mul_zero] at ht
  apply ht.congr
  intro n
  refine Eq.trans (congrArg (τ.real Set.univ * ·) (integral_congr_ae ?_)) (hi n).2.symm
  filter_upwards [he] with x hx
  simp only [hx]

end Kawasaki

