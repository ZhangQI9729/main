import Kawasaki.RealTestAction

/-! Reality of both spacetime Wick powers for arbitrary martingale solutions. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}

theorem Comparison.WickOn.real {D : ℝ} {q : ℕ} (hg : WickOn P Y D T q G)
    (hr : ∀ᵐ w ∂P, ∀ t, RealSpectrum (coeff H (-1) (Y.state zero_lt_one t w)))
    :
    ∀ᵐ w ∂P, ∀ᵐ t ∂volume.restrict (Ioc 0 T), RealSpectrum (coeff H (-(1/8)) (G (w,t))) := by
  obtain ⟨φ,_,hφ⟩ := hg.product.exists_seq_tendsto_ae
  filter_upwards [hr,Measure.ae_ae_of_ae_prod hφ] with w hw he
  filter_upwards [he] with t ht'
  apply real_closed.mem_of_tendsto ((continuous_pi (coeff_cont H _)).continuousAt.tendsto.comp ht')
  filter_upwards with n
  change RealSpectrum (coeff H (-(1/8))
    (wickField H (-1) (-(1/8)) D q (φ n) (Y.state zero_lt_one t w)))
  rw [wickField_coeff]
  exact wick_real H (hw t) D q _

theorem ProcessWick.real {D : ℝ} {q : ℕ} (hg : ProcessWick P Y D q G)
    (hr : ∀ᵐ w ∂P, ∀ t, RealSpectrum (coeff H (-1) (Y.state zero_lt_one t w)))
    (ht : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ᵐ t ∂volume.restrict (Ioc 0 T), RealSpectrum (coeff H (-(1/8)) (G (w,t))) := by
  exact Comparison.WickOn.real ⟨hg.1,hg.2 T ht⟩ hr

omit [IsProbabilityMeasure P] in
theorem MartingaleSolution.state_real (h : MartingaleSolution P 𝓕 Y M a d ν A χ G L) :
    ∀ᵐ w ∂P, ∀ t, RealSpectrum (coeff H (-1) (Y.state zero_lt_one t w)) :=
  h.mass.mono fun _ hw t => (hw _ (le_max_left 0 t) _ zero_lt_one).2

theorem MartingaleSolution.powers_real (h : MartingaleSolution P 𝓕 Y M a d ν A χ G L)
    (hc : χ ≠ 0) (ht : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      RealSpectrum (coeff H (-(1/8)) (G (w,t))) ∧ RealSpectrum (coeff H (-(1/8)) (L (w,t))) := by
  filter_upwards [(h.wick hc).1.real h.state_real ht,(h.wick hc).2.real h.state_real ht]
    with w hw hw'
  exact hw.and hw'

end Kawasaki

