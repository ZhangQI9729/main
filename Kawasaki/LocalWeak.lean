import Kawasaki.WeakTests

/-! The weak equation on a fixed time interval only needs convergence of cubic cutoffs on this interval. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
theorem weak_eq_on {c : ℝ}
    (hr : ∀ᵐ w ∂P, ∀ t, RealSpectrum (coeff H (-1) (Y.state zero_lt_one t w)))
    (hg : χ ≠ 0 → WickOn P Y c T 3 L) :
    ∀ᵐ w ∂P, ∀ p : Probe, ∀ t ∈ Icc 0 T,
      p.weakMP ν A χ Y L t w = processMP Y L ν A χ p t w := by
  have hL : ∀ᵐ w ∂P, ∀ᵐ u ∂volume.restrict (Ioc 0 T),
      χ ≠ 0 → RealSpectrum (coeff H (-(1/8)) (L (w,u))) := by
    by_cases hc : χ = 0
    · exact ae_of_all _ fun _ => ae_of_all _ fun _ hn => (hn hc).elim
    exact ((hg hc).real hr).mono fun _ hw => hw.mono fun _ hu _ => hu
  filter_upwards [hr,hL] with w hw hz p t ht'
  simp only [Probe.weakMP,FieldVersions.asDual,Function.comp_apply,Probe.test,processMP,
    Probe.mp,fluctuation,Probe.view,Probe.drift,little_evaluation zero_lt_one _ (hw _)]
  congr 1
  rw [intervalIntegral.integral_of_le ht'.1,intervalIntegral.integral_of_le ht'.1]
  apply integral_congr_ae
  filter_upwards [hz.filter_mono (ae_mono (Measure.restrict_mono
    (Ioc_subset_Ioc_right ht'.2) le_rfl))] with u hu
  simp only [Probe.weakDrift,Probe.linear,Probe.lap,driftFunctional,driftTest,
    little_evaluation zero_lt_one _ (hw u)]
  by_cases hc : χ = 0
  · rw [hc,zero_mul,zero_mul]
  rw [little_evaluation rough_pos _ (hu hc)]


end Kawasaki

