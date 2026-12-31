import Kawasaki.ConvolutionGalerkinWindow

/-! One deterministic sequence for the entire positive half-line and the full family of initial values. -/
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

theorem StationaryConvolution.galerkin_windows (hx : StationaryConvolution P B a d hν X)
    (hb : TwoSided P B) (H : Cutoff ρ) (ha : 0 < a) (hd : 0 < d) (hc : 0 < χ)
    {V : FieldVersions H W} {U R : WickMap H}
    (h : StationarySolution μ V M a d ν A χ U R)
    (hp : (μ.map (position V 0)).IsOpenPosMeasure) :
    ∃ (φ : ℕ → ℕ) (Z : ∀ m, Ω → C(Window (horizon m), Spectrum))
        (Y : ∀ m, Ω → Fin 3 → Paths H (horizon m))
        (E : ∀ m, Evolution H M (wickScale a d ν) ν A χ (1/(a*d^2)) (horizon m)),
      StrictMono φ ∧
      (∀ m, (∀ t, ∀ᵐ w ∂P, Z m w t = assemble 0 (X w t.val)) ∧
        Limits P H (1/8) 0 (wickScale a d ν) (Z m) (Y m) ∧
        RestartLaw μ V.history (position V) (E m)) ∧
      ∀ᵐ w ∂P, ∀ m, let u := noisePath (horizon_pos m).le (scaled B a d) w
        GalerkinOn (horizon_pos m).le H M (wickScale a d ν) ν A χ u (Y m w)
          (fun p => (E m).run p u) φ := by
  have hex (m : ℕ) : ∃ (Z : Ω → C(Window (horizon m), Spectrum))
      (Y : Ω → Fin 3 → Paths H (horizon m)), (∀ t, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val)) ∧
      Limits P H (1/8) 0 (wickScale a d ν) Z Y := by
    obtain ⟨Z,_,hz,hw⟩ := hx.wick 0 _ (horizon_pos m)
    obtain ⟨Y,hy⟩ := hw H (1/8) (by norm_num) (by norm_num)
    exact ⟨Z,Y,by simpa using hz,hy⟩
  choose Z Y hz hy using hex
  let S := fun m => GalerkinWindow P B V μ (horizon_pos m) M a d ν A χ (Y m)
  have hs (m) (φ : ℕ → ℕ) (hφ : StrictMono φ) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ S m (φ ∘ ψ) :=
    hx.galerkin_window hb ha hd (horizon_pos m) hc (hz m) (hy m) h hp hφ
  obtain ⟨φ,hφ,hg⟩ := window_sequence hs
    (fun _ _ hg _ hψ _ he => GalerkinWindow.refine hg hψ he)
  unfold S GalerkinWindow at hg
  choose E hr hE using hg
  exact ⟨φ,Z,Y,E,hφ,fun m => ⟨hz m,hy m,hr m⟩,ae_all_iff.mpr hE⟩

end Kawasaki.Convolution

