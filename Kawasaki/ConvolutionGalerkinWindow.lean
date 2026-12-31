import Kawasaki.ConvolutionWindowSequence

/-! Given any increasing sequence of radii, refine it on a prescribed window. -/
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
variable {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {V : FieldVersions H W} {U R : WickMap H}

def GalerkinWindow (P : Measure Ω) (B : RealMode → ℝ → Ω → ℝ)
    (V : FieldVersions H W) (μ : Measure W) (ht : 0 < T)
    (M a d ν A χ : ℝ) (Y : Ω → Fin 3 → Paths H T) (φ : ℕ → ℕ) :=
  ∃ E : Evolution H M (wickScale a d ν) ν A χ (1/(a*d^2)) T,
    RestartLaw μ V.history (position V) E ∧ ∀ᵐ w ∂P,
      let u := noisePath ht.le (scaled B a d) w
      GalerkinOn ht.le H M (wickScale a d ν) ν A χ u (Y w) (fun p => E.run p u) φ

theorem StationaryConvolution.galerkin_window (hx : StationaryConvolution P B a d hν X)
    (hb : TwoSided P B) (ha : 0 < a) (hd : 0 < d) (ht : 0 < T) (hc : 0 < χ)
    (hz : ∀ t, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val))
    (hy : Limits P H (1/8) 0 (wickScale a d ν) Z Y)
    (h : StationarySolution μ V M a d ν A χ U R)
    (hp : (μ.map (position V 0)).IsOpenPosMeasure) (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ GalerkinWindow P B V μ ht M a d ν A χ Y (φ ∘ ψ) := by
  obtain ⟨E,α,hα,hE,hr⟩ := disk_evolution ht.le ha hd hν hc h hp hφ
  obtain ⟨β,hβ,hb'⟩ := hx.disk_refine hb ha hd ht hc hz hy (hφ.comp hα) hE
  exact ⟨α ∘ β,hα.comp hβ,E,hr,hb'⟩

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem GalerkinWindow.refine {ht : 0 < T} (h : GalerkinWindow P B V μ ht M a d ν A χ Y φ)
    (hψ : Tendsto ψ atTop atTop) {δ : ℕ → ℕ} (he : φ ∘ ψ =ᶠ[atTop] δ) :
    GalerkinWindow P B V μ ht M a d ν A χ Y δ := by
  obtain ⟨E,hr,hh⟩ := h
  exact ⟨E,hr,hh.mono fun _ hw => hw.refine hψ he⟩

end Kawasaki.Convolution

