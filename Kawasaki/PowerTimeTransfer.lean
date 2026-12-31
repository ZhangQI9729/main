import Kawasaki.StationaryCutoffs
import Kawasaki.MarginalTimeLimit

/-! A single actual power, both cutoff families, and any path law absolutely continuous with respect to the stationary law. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {D M s a d ν A χ r p T : ℝ} {m : ℕ}
    {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {μ : Measure (Little H (-1))} [IsProbabilityMeasure μ]
    {Y : FieldVersions H W} {U V : WickMap H} {S : Little H (-1) → Spectrum}
    {Q : Measure W} [IsProbabilityMeasure Q] {F : WickMap H}

theorem GaussianWick.time_transfer (h : GaussianWick μ D m S)
    (hr : ∀ b J, AllLp μ (TwoCutoffs H (1/8) D m b J))
    (hl : ∀ t, Q.map (Y.state zero_lt_one t) = μ)
    (hac : P ≪ Q) (hf : WickVersion μ D m F) (τ : Measure ℝ) [IsFiniteMeasure τ]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : q ≠ ∞) :
    (∀ᵐ w ∂P, MemLp (fun t => F (Y.base (w,t))) q τ) ∧
      ∀ b : Bool, TendstoInMeasure P (fun J => asTimeLp τ q (TwoCutoffs H (1/8) D m b J ∘ Y.base))
        atTop (asTimeLp τ q (F ∘ Y.base)) := by
  have hu : ∀ᵐ t ∂τ, Q.map (fun w => Y.base (w,t)) = μ := ae_of_all _ hl
  have hm : Measurable Y.base := Y.joint _
  have ht := marginal_path_lp hq hm hu hf.meas hf.moments
  obtain ⟨G,hG,_,hL⟩ := h.2 (1/8) (by norm_num)
  have he : G =ᵐ[μ] F := (hG.agrees hf).mono fun _ h => coeff_injective H _ h
  exact ⟨hac.ae_le ht,fun b => (hL b).time_limit he (cutoff_meas H _ _ _ _) hf.meas
    (hr b) hf.moments hm hu hac hq⟩

end Kawasaki.Wick

