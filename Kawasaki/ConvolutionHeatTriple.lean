import Kawasaki.ConvolutionPastValue
import Kawasaki.EnergyHeatPowers

/-! Identification of every sharp Galerkin triple with the heat lift of the initial field and the future noise. -/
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
theorem StationaryConvolution.heat_triple (h : StationaryConvolution P B a d hν X)
    (hb : TwoSided P B) (ht : 0 < T) (hz : ∀ t, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val))
    (hy : Limits P H (1/8) 0 (wickScale a d ν) Z Y) :
    ∀ᵐ w ∂P, ∀ n : ℕ, 0 < n →
      enhancedHeat ht.le H (wickScale a d ν) ν n (state (assemble 0 (X w 0)))
        (noisePath ht.le (scaled B a d) w) = triple Z H (1/8) (wickScale a d ν) true n w := by
  let t₀ : Window T := ⟨0,le_rfl,ht.le⟩
  filter_upwards [h.centered hb ht 0 hz hy.first,h.increments.real hb ht.le hz,hy.first,hz t₀]
    with w hl hu he h₀ n hn
  have hx : viewPath (Y w 0) t₀ = state (assemble 0 (X w 0)) :=
    congrArg state ((he t₀).trans h₀)
  have hg : centeredPath (viewPath (Y w 0)) = Z w := by
    ext1 t
    have hh : RealAt 0 (Y w 0 t) := by
      unfold RealAt data
      rw [he,Complex.ofReal_zero]
      exact hu t
    exact (loc_spec hh).trans (he t)
  rw [← hx,hl.enhanced hn hν]
  unfold sharpPowers
  rw [hg]
  rfl

end Kawasaki.Convolution

