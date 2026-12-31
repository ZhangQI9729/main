import Kawasaki.RadiusMoments

/-! Real-radius convergence in the single-time and path-time norms, and in probability on time Lᵖ. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
open Chaos
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {D M s a d ν A χ p T : ℝ} {m : ℕ}
    {W : Type} [MeasurableSpace W] {P Q : Measure W}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {μ γ : Measure (Little H (-1))} [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    {Y : FieldVersions H W} {U V : WickMap H} {F : Little H (-1) → Little H (-s)}
    {r : ℕ → ℝ} {Φ : ProbabilityMeasure Spectrum}

omit [IsProbabilityMeasure μ] in
theorem RadiusLimits.elp (h : RadiusLimits μ D m F) (hf : WickVersion μ D m F)
    (b : Bool) (hp : 1 ≤ p) :
    Tendsto (fun R => eLpNorm (radiusCut H s D m b R - F) (ENNReal.ofReal p) μ)
      atTop (𝓝 0) :=
  tendsto_of_unitRadii fun r hr => (h.2 b r hr).elp (fun i => h.1 b (r i)) hf.moments hp

theorem RadiusLimits.elp_time (h : RadiusLimits μ D m F) (hf : WickVersion μ D m F)
    (hl : ∀ t, Q.map (Y.state zero_lt_one t) = μ)
    (b : Bool) (hp : 1 ≤ p) (τ : Measure ℝ) [IsFiniteMeasure τ] :
    Tendsto (fun R => eLpNorm (fun z => radiusCut H s D m b R (Y.base z) - F (Y.base z))
      (ENNReal.ofReal p) (Q.prod τ)) atTop (𝓝 0) := by
  have hu : ∀ᵐ t ∂τ, Q.map (fun w => Y.base (w,t)) = μ := ae_of_all _ hl
  have hm : Measurable Y.base := Y.joint _
  have hh (R) := radius_meas H s D m b R
  apply tendsto_of_unitRadii
  intro r hr
  have h₁ (i) := (h.1 b (r i)).time (hh (r i)) hm hu
  have h₂ := hf.moments.time hf.meas hm hu
  apply MomentLimit.elp _ h₁ h₂ hp
  intro q hq
  have ht := (h.2 b r hr q hq).const_mul (τ.real univ)
  rw [mul_zero] at ht
  apply ht.congr
  intro i
  obtain ⟨hi,hi'⟩ := marginal_integral hm hu
    (((hh (r i)).sub hf.meas).norm.pow_const q)
    (((h.1 b (r i)).sub hf.moments).norm_rpow (zero_le_one.trans hq))
  exact hi'.symm.trans (integral_prod _ hi).symm

theorem RadiusLimits.time (h : RadiusLimits μ D m F) (hf : WickVersion μ D m F)
    (hl : ∀ t, Q.map (Y.state zero_lt_one t) = μ) (hac : P ≪ Q)
    (b : Bool) (τ : Measure ℝ) [IsFiniteMeasure τ] (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) :
    TendstoInMeasure P (fun R => asTimeLp τ q (radiusCut H s D m b R ∘ Y.base))
      atTop (asTimeLp τ q (F ∘ Y.base)) := by
  have hu : ∀ᵐ t ∂τ, Q.map (fun w => Y.base (w,t)) = μ := ae_of_all _ hl
  intro ε hε
  apply tendsto_of_unitRadii
  intro r hr
  exact ((h.2 b r hr).time_limit EventuallyEq.rfl (fun _ => radius_meas _ _ _ _ _ _) hf.meas
    (fun _ => h.1 _ _) hf.moments (Y.joint _) hu hac hq) ε hε

end Kawasaki.Wick

