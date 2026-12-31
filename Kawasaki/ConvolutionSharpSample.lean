import Kawasaki.ConvolutionEnergy
import Kawasaki.EnergyGalerkinLimit

/-! Pathwise convergence of all sharp renormalized powers along a deterministic refinement. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode JumpSystem
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν} {B : RealMode → ℝ → Ω → ℝ}
  {ρ : Plane → ℝ} {H : Cutoff ρ} {X : Ω → ℝ → RealMode → ℝ}
  {Z : Ω → C(Window T,Spectrum)}
open TopologicalSpace
open Energy Comparison
variable {Y : Ω → Fin 3 → C(Window T,Little H roughOrder)}
  {χ A σ : ℝ} {Q : Measure (Noise T)}
variable {φ ψ : ℕ → ℕ}

omit [IsProbabilityMeasure P] in
theorem Limits.sharp_sample (hy : Limits P H (1/8) 0 D Z Y)
    (hr : ∀ᵐ w ∂P, ∀ s, Z w s 0 = 0 ∧ RealSpectrum (Z w s)) (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ w ∂P,
      Tendsto (fun j => sharpPowers H D (φ (ψ j)) (viewPath (Y w 0))) atTop (𝓝 (Y w)) := by
  have hu := Wick.probability_of_moments (hy.approximants true) hy.lp (hy.convergence true)
  obtain ⟨ψ,hψ,h⟩ := (hu.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [h,hy.first,hr] with w hw he hr'
  have hc : centeredPath (viewPath (Y w 0)) = Z w := by
    ext1 t
    have hh : RealAt 0 (Y w 0 t) := by
      unfold RealAt data
      rw [he,Complex.ofReal_zero]
      exact hr' t
    exact (loc_spec hh).trans (he t)
  unfold sharpPowers
  rw [hc]
  exact hw

end Kawasaki.Convolution

