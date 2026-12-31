import Kawasaki.ConvolutionEnhancement
import Kawasaki.EnergyMildSample

/-! A deterministic refinement shared by the two regularities of the stochastic convolution. -/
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
variable {κ : ℝ} {V : Ω → Fin 3 → C(Window T,Little H (-κ))}

omit [IsProbabilityMeasure P] in
theorem Limits.common_cutoffs (hy : Limits P H (1/8) 0 D Z Y) (hv : Limits P H κ 0 D Z V)
    (hr : ∀ᵐ w ∂P, ∀ t, Z w t 0 = 0 ∧ RealSpectrum (Z w t)) (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ w ∂P,
      centeredPath (viewPath (Y w 0)) = Z w ∧
      WickTriple D (φ ∘ ψ) (viewPath (Y w 0)) (Y w) ∧
      SmoothTriple D (φ ∘ ψ) (centeredPath (viewPath (Y w 0))) (V w) := by
  obtain ⟨δ,hδ,he⟩ := hy.enhance hr hφ
  have hu := Wick.probability_of_moments (hv.approximants false) hv.lp (hv.convergence false)
  obtain ⟨ψ,hψ,h⟩ := (hu.comp (hφ.comp hδ).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨δ ∘ ψ,hδ.comp hψ,?_⟩
  filter_upwards [he,h,hy.first,hr] with w he' hw hf hr'
  have hc : centeredPath (viewPath (Y w 0)) = Z w := by
    ext1 t
    have hh : RealAt 0 (Y w 0 t) := by
      unfold RealAt data
      rw [hf,Complex.ofReal_zero]
      exact hr' t
    exact (loc_spec hh).trans (hf t)
  refine ⟨hc,fun j => (he' j).comp hψ.tendsto_atTop,?_⟩
  rw [hc]
  exact fun j => ((continuous_apply j).tendsto _).comp hw

end Kawasaki.Convolution

