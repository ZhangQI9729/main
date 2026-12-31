import Kawasaki.ConvolutionSharpSample
import Kawasaki.EnergyGalerkinOn

/-! The stationary dense comparison and the Gaussian Wick bounds hold together for any realization of the drivers. -/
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

theorem StationaryConvolution.disk_refine (hx : StationaryConvolution P B a d hν X)
    (hb : TwoSided P B) (ha : 0 < a) (hd : 0 < d) (ht : 0 < T) (hc : 0 < χ)
    (hz : ∀ t, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val))
    (hy : Limits P H (1/8) 0 (wickScale a d ν) Z Y)
    {E : Evolution H M (wickScale a d ν) ν A χ (1/(a*d^2)) T}
    (hφ : StrictMono φ) (he : DiskEvolution E φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ w ∂P,
      let u := noisePath ht.le (scaled B a d) w
      GalerkinOn ht.le H M (wickScale a d ν) ν A χ u (Y w) (fun p => E.run p u) (φ ∘ ψ) := by
  have hr := hx.increments.real hb ht.le hz
  obtain ⟨ψ,hψ,h⟩ := hy.sharp_sample hr hφ
  obtain ⟨δ,hδ,hh⟩ := hy.enhance hr E.G.seq
  have hu := (he.refine hψ.tendsto_atTop).and (E.enhanced_all_starts hc)
  rw [← hb.noise_law ha hd ht.le E.wiener] at hu
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [h,hh,hx.centered hb ht M hz hy.first,
    ae_of_ae_map (hb.noise_meas ht.le a d).aemeasurable hu] with w hw ht' hl hk
  have hm : Continuous (fun W : Fin 3 → Paths H T => ‖W‖) := continuous_norm
  have hk' := ((hm.tendsto _).comp hw).eventually_le_const (lt_add_one _)
  exact ⟨hl,hw,fun _ hn => hl.diskRun_solution hn hν hc _ _,
    E.disk_limit hk.1 hc hl (hφ.comp hψ).tendsto_atTop hk',hk.2 δ hδ _ hl _ ht'⟩

end Kawasaki.Convolution

