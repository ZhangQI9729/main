import Kawasaki.ConvolutionEnhancement

/-! The critical energy problem with the limiting Wick powers on the given driving probability space. -/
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

theorem TwoSided.energy (hb : TwoSided P B) (ha : 0 < a) (hd : 0 < d)
    (ht : 0 < T) (hc : 0 < χ)
    (E : Evolution H M (wickScale a d ν) ν A χ (1/(a*d^2)) T) :
    ∃ (X : Ω → ℝ → RealMode → ℝ) (Z : Ω → C(Window T,Spectrum))
        (Y : Ω → Fin 3 → Paths H T) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ StationaryConvolution P B a d E.G.hn X ∧
      StronglyMeasurable Z ∧ (∀ t : Window T, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val)) ∧
      Limits P H (1/8) 0 (wickScale a d ν) Z Y ∧
      ∀ᵐ w ∂P, let ξ := noisePath ht.le (scaled B a d) w
        let z := viewPath (Y w 0)
        LinearReference ht.le H M ν ξ z ∧
        WickTriple (wickScale a d ν) (E.G.φ ∘ ψ) z (Y w) ∧
        ∀ p R, EnhancedEquation ht.le M ν A χ p z (Y w) R ↔ R = E.run p ξ - z := by
  obtain ⟨X,Z,Y,hx,hm,hz,hy,hr⟩ := hb.shifted ha hd ht hc E
  obtain ⟨ψ,hψ,h⟩ := hy.enhance (hx.increments.real hb ht.le hz) E.G.seq
  have hu := E.enhanced_all_starts hc
  rw [← hb.noise_law ha hd ht.le E.wiener] at hu
  refine ⟨X,Z,Y,ψ,hψ,hx,hm,hz,hy,?_⟩
  filter_upwards [hr,h,ae_of_ae_map (hb.noise_meas ht.le a d).aemeasurable hu]
    with w hw he hs
  exact ⟨hw.1,he,hs _ hψ _ hw.1 _ he⟩

theorem TwoSided.critical_energy (hb : TwoSided P B) (H : Cutoff ρ) (M A : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hn : 0 < ν) (ht : 0 < T) :
    ∃ (X : Ω → ℝ → RealMode → ℝ) (Z : Ω → C(Window T,Spectrum)) (Y : Ω → Fin 3 → Paths H T),
      StationaryConvolution P B a d hn X ∧ StronglyMeasurable Z ∧
      (∀ t : Window T, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val)) ∧
      Limits P H (1/8) 0 (wickScale a d ν) Z Y ∧
      ∀ᵐ w ∂P, LinearReference ht.le H M ν (noisePath ht.le (scaled B a d) w)
        (viewPath (Y w 0)) ∧ ∀ p, ∃! R,
          EnhancedEquation ht.le M ν A (d^2/(6*a)) p (viewPath (Y w 0)) (Y w) R := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,F,_⟩ := fixed_mean H M A ha hd hn (Or.inl rfl)
  obtain ⟨X,Z,Y,_,_,hx,hm,hz,hy,hr⟩ := hb.energy ha hd ht (by positivity) (F.atTime T ht.le)
  refine ⟨X,Z,Y,hx,hm,hz,hy,?_⟩
  filter_upwards [hr] with w hw
  exact ⟨hw.1,fun p => ⟨_,(hw.2.2 p _).mpr rfl,fun R => (hw.2.2 p R).mp⟩⟩

end Kawasaki.Convolution

