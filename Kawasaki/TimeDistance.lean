import Kawasaki.DistancePower

/-! Almost-sure uniform time error, with no moment of the random multiplier required. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
variable {W E : Type} [MeasurableSpace W] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {P : Measure W} [IsFiniteMeasure P]
    {τ : Measure ℝ} [IsFiniteMeasure τ] {X Y : ℕ → W × ℝ → E}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Z : W → Lp E p τ}

theorem time_distance (hp : p ≠ ∞)
    (hm : ∀ i, Measurable (X i)) (hn : ∀ i, Measurable (Y i))
    (hx : ∀ i w, MemLp (fun t => X i (w,t)) p τ)
    (hy : ∀ i w, MemLp (fun t => Y i (w,t)) p τ)
    (h : TendstoInMeasure P (fun i => asTimeLp τ p (X i)) atTop Z)
    (he : ∀ᵐ w ∂P, ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ᵐ t ∂τ, ‖Y i (w,t) - X i (w,t)‖ ≤ u i) :
    TendstoInMeasure P (fun i => asTimeLp τ p (Y i)) atTop Z := by
  have hp' := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out : 0 < p).ne' hp
  apply distance_power hp' h
  · intro i
    simp_rw [timeLp_dist hp (hy i _) (hx i _)]
    exact (((hn i).sub (hm i)).norm.pow_const p.toReal).stronglyMeasurable.integral_prod_right'.measurable
  filter_upwards [he] with w hw
  obtain ⟨u,hu,he⟩ := hw
  have ht := (hu.rpow_const (Or.inr hp'.le)).const_mul (τ.real univ)
  rw [Real.zero_rpow hp'.ne',mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [he] with i hi
  rw [timeLp_dist hp (hy i w) (hx i w),← smul_eq_mul,← integral_const]
  apply integral_mono_ae ((hy i w).sub (hx i w)).integrable_norm_rpow' (integrable_const _)
  exact hi.mono fun t he' => Real.rpow_le_rpow (norm_nonneg _) he' hp'.le

end Kawasaki

