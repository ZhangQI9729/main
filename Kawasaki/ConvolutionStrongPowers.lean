import Kawasaki.ConvolutionCompatibility

/-! The same stationary convolution and Wick data in every admissible negative regularity, and energy solutions for every initial point. -/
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

theorem TwoSided.strong_powers (hb : TwoSided P B) (H : Cutoff ρ) (M A : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hn : 0 < ν) (ht : 0 < T)
    (hs : 0 < s) (hs' : s ≤ 1/8) :
    ∃ (X : Ω → ℝ → RealMode → ℝ) (Z : Ω → C(Window T,Spectrum))
        (Y : Ω → Fin 3 → Paths H T) (V : Ω → Fin 3 → C(Window T,Little H (-s))) (φ : ℕ → ℕ),
      StationaryConvolution P B a d hn X ∧
      (∀ t : Window T, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val)) ∧
      Limits P H (1/8) 0 (wickScale a d ν) Z Y ∧
      Limits P H s 0 (wickScale a d ν) Z V ∧ StrictMono φ ∧
      ∀ᵐ w ∂P, let z := viewPath (Y w 0)
        LinearReference ht.le H M ν (noisePath ht.le (scaled B a d) w) z ∧
        (∀ j t, coeff H roughOrder (Y w j t) = coeff H (-s) (V w j t)) ∧
        (∀ j t, ‖Y w j t‖ ≤ ‖V w j t‖) ∧
        WickTriple (wickScale a d ν) φ z (Y w) ∧
        ∀ p, ∃! R, EnhancedEquation ht.le M ν A (d^2/(6*a)) p z (Y w) R := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,F,_⟩ := fixed_mean H M A ha hd hn (Or.inl rfl)
  let E := F.atTime T ht.le
  obtain ⟨X,hx⟩ := hb.convolution ha hd hn
  obtain ⟨Z,_,hz,hw⟩ := hx.wick 0 T ht
  obtain ⟨Y,hy⟩ := hw H (1/8) (by norm_num) (by norm_num)
  obtain ⟨V,hv⟩ := hw H s hs (by linarith)
  have hz' : ∀ t : Window T, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val) := by simpa using hz
  have hc : 0 < d^2/(6*a) := by positivity
  obtain ⟨ψ,hψ,h⟩ := hy.enhance (hx.increments.real hb ht.le hz') E.G.seq
  have hu := E.enhanced_all_starts hc
  rw [← hb.noise_law ha hd ht.le E.wiener] at hu
  refine ⟨X,Z,Y,V,E.G.φ ∘ ψ,hx,hz',hy,hv,E.G.seq.comp hψ,?_⟩
  filter_upwards [hx.centered hb ht M hz' hy.first,hy.compatible hv,hy.norm_le hv hs',h,
    ae_of_ae_map (hb.noise_meas ht.le a d).aemeasurable hu] with w hr he hl hh hg
  refine ⟨hr,he,hl,hh,fun p => ?_⟩
  have hp := hg _ hψ _ hr _ hh p
  exact ⟨_,(hp _).mpr rfl,fun _ => (hp _).mp⟩

end Kawasaki.Convolution

