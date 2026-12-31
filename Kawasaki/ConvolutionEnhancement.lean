import Kawasaki.ConvolutionCriticalEquation
import Kawasaki.EnergyEnhancedStarts

/-! One deterministic refinement giving all three continuous Wick paths simultaneously. -/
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
theorem Limits.enhance (hy : Limits P H (1/8) 0 D Z Y)
    (hr : ∀ᵐ w ∂P, ∀ s, Z w s 0 = 0 ∧ RealSpectrum (Z w s)) (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ w ∂P,
      WickTriple D (φ ∘ ψ) (viewPath (Y w 0)) (Y w) := by
  have hu := Wick.probability_of_moments (hy.approximants false) hy.lp (hy.convergence false)
  obtain ⟨ψ,hψ,h⟩ := (hu.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [h,hy.first,hr] with w hw he hr' j
  have hc : centeredPath (viewPath (Y w 0)) = Z w := by
    ext1 t
    have hh : RealAt 0 (Y w 0 t) := by
      unfold RealAt data
      rw [he,Complex.ofReal_zero]
      exact hr' t
    exact (loc_spec hh).trans (he t)
  unfold smoothPowers
  rw [hc]
  exact ((continuous_apply j).tendsto _).comp hw

omit [IsProbabilityMeasure P] in
theorem LeftLimit.real (h : LeftLimit P B a d ν X) (hb : TwoSided P B) (ht : 0 ≤ T)
    (hz : ∀ t, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val)) :
    ∀ᵐ w ∂P, ∀ s, Z w s 0 = 0 ∧ RealSpectrum (Z w s) := by
  have hz' : ∀ t, ∀ᵐ w ∂P, Z w t = assemble ((0:ℝ):ℂ) (X w t.val) := by simpa using hz
  filter_upwards [h.simultaneous hb ht hz'] with w hw s
  rw [hw,assemble_zero]
  exact ⟨Complex.ofReal_zero,assemble_real _ _⟩

end Kawasaki.Convolution

