import Kawasaki.ConvolutionGalerkinWindows

/-! Sharp Galerkin convergence for the critical model without an assumed equilibrium, approximation estimate or solution map. -/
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

theorem TwoSided.galerkin (hb : TwoSided P B) (H : Cutoff ρ) (M A : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hn : 0 < ν) :
    ∃ (X : Ω → ℝ → RealMode → ℝ) (φ : ℕ → ℕ)
        (Z : ∀ m, Ω → C(Window (horizon m), Spectrum))
        (Y : ∀ m, Ω → Fin 3 → Paths H (horizon m))
        (F : ∀ m, Phase → Noise (horizon m) → Trajectory (horizon m)),
      StationaryConvolution P B a d hn X ∧ StrictMono φ ∧
      (∀ m, (∀ t, ∀ᵐ w ∂P, Z m w t = assemble 0 (X w t.val)) ∧
        Limits P H (1/8) 0 (wickScale a d ν) (Z m) (Y m) ∧
        Measurable (Function.uncurry (F m)) ∧
        ∀ n, 0 < n → Measurable (Function.uncurry
          (diskRun (horizon_pos m).le ρ (wickScale a d ν) M ν A (d^2/(6*a)) n))) ∧
      ∀ᵐ w ∂P, ∀ m, let u := noisePath (horizon_pos m).le (scaled B a d) w
        GalerkinOn (horizon_pos m).le H M (wickScale a d ν) ν A (d^2/(6*a)) u (Y m w)
          (fun p => F m p u) φ := by
  obtain ⟨_,_,Φ,W,mW,μ,hμ,V,U,R,_,_,_,h,hs,_⟩ := fixed_mean H M A ha hd hn (Or.inl rfl)
  have hp : (μ.map (position V 0)).IsOpenPosMeasure := hs.initial.symm ▸ hs.support
  have hc : 0 < d^2/(6*a) := by positivity
  obtain ⟨X,hx⟩ := hb.convolution ha hd hn
  obtain ⟨φ,Z,Y,E,hφ,he,hg⟩ := hx.galerkin_windows hb H ha hd hc h hp
  exact ⟨X,φ,Z,Y,fun m => (E m).run,hx,hφ,fun m => ⟨(he m).1,(he m).2.1,
    (E m).G.flow_meas (E m).N,fun _ hn' => diskRun_meas _ H _ _ _ hn' hn hc⟩,hg⟩

end Kawasaki.Convolution

