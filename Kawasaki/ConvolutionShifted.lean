import Kawasaki.ConvolutionCentered

/-! The shifted equation on the original probability space, simultaneously for all initial conditions. -/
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

theorem TwoSided.shifted (hb : TwoSided P B) (ha : 0 < a) (hd : 0 < d)
    (ht : 0 < T) (hc : 0 < χ)
    (E : Evolution H M (wickScale a d ν) ν A χ (1/(a*d^2)) T) :
    ∃ (X : Ω → ℝ → RealMode → ℝ) (Z : Ω → C(Window T,Spectrum))
        (Y : Ω → Fin 3 → Paths H T), StationaryConvolution P B a d E.G.hn X ∧
      StronglyMeasurable Z ∧ (∀ t : Window T, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val)) ∧
      Limits (T := T) P H (1/8) 0 (wickScale a d ν) Z Y ∧
      ∀ᵐ w ∂P, let ξ := noisePath ht.le (scaled B a d) w
        let z := viewPath (Y w 0)
        LinearReference ht.le H M ν ξ z ∧
        ∀ p R, ShiftedEquation ht.le ρ M (wickScale a d ν) ν A χ E.G.φ p z R ↔
          R = E.run p ξ - z := by
  obtain ⟨X,hx⟩ := hb.convolution ha hd E.G.hn
  obtain ⟨Z,hm,hz,hw⟩ := hx.wick 0 T ht
  obtain ⟨Y,hy⟩ := hw H (1/8) (by norm_num) (by norm_num)
  have hz' : ∀ t : Window T, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val) := by simpa using hz
  refine ⟨X,Z,Y,hx,hm,hz',hy,?_⟩
  have hu := E.shifted_all_starts hc
  rw [← hb.noise_law ha hd ht.le E.wiener] at hu
  filter_upwards [hx.centered hb ht M hz' hy.first,
    ae_of_ae_map (hb.noise_meas ht.le a d).aemeasurable hu] with w href he
  exact ⟨href,he _ href⟩

end Kawasaki.Convolution

