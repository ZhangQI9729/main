import Kawasaki.EnergyShiftTest

/-! Comparison of bounded tests using convergence on a high probability event. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {σ : ℝ} {Q : Measure (Noise T)} {B : RealMode → ℝ → W → ℝ}
  {x y z : Phase} {w u : Noise T} {L : ℝ}
open scoped BoundedContinuousFunction

theorem event_test [IsProbabilityMeasure P] {S : Set W} {f : W → ℝ} {g : ℕ → W → ℝ}
    {a c : ℝ} (hs : MeasurableSet S) (hf : Measurable f) (hg : ∀ n, Measurable (g n))
    (hb : ∀ w, ‖f w‖ ≤ 1) (hc : ∀ n w, ‖g n w‖ ≤ 1)
    (ht : ∀ᵐ w ∂P, w ∈ S → Tendsto (fun n => g n w) atTop (𝓝 (f w)))
    (ha : ∀ n, |a - ∫ w, g n w ∂P| ≤ c) :
    |a - ∫ w, f w ∂P| ≤ c + 2*P.real Sᶜ := by
  have hi := (integrable_const (μ := P) (1:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ hb)
  have hj (n : ℕ) := (integrable_const (μ := P) (1:ℝ)).mono' (hg n).aestronglyMeasurable
    (ae_of_all _ (hc n))
  have hp : Tendsto (fun n => ∫ w in S, g n w ∂P) atTop (𝓝 (∫ w in S, f w ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hg n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hc n))
    filter_upwards [ae_restrict_of_ae ht,ae_restrict_mem hs] with w hw hs'
    exact hw hs'
  have hlim := ((tendsto_const_nhds (x := a)).sub
    (hp.add_const (∫ w in Sᶜ, f w ∂P))).abs
  rw [integral_add_compl hs hi] at hlim
  apply le_of_tendsto hlim
  refine Eventually.of_forall fun n => ?_
  have hk := norm_integral_le_of_norm_le_const (μ := P.restrict Sᶜ)
    (ae_of_all _ (hc n))
  have hl := norm_integral_le_of_norm_le_const (μ := P.restrict Sᶜ)
    (ae_of_all _ hb)
  simp only [norm_eq_abs,measureReal_restrict_apply_univ,one_mul] at hk hl
  have hu := ha n
  rw [← integral_add_compl hs (hj n)] at hu
  rw [abs_le] at hk hl hu ⊢
  constructor <;> linarith

end Kawasaki.Energy

