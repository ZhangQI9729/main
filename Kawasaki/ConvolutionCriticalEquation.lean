import Kawasaki.ConvolutionShifted
import Kawasaki.EnergyFixedMean

/-! The critical shifted problem without an input flow or an input stationary solution. -/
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

theorem TwoSided.critical_shifted (hb : TwoSided P B) (H : Cutoff ρ) (M A : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hn : 0 < ν) (ht : 0 < T) :
    ∃ (φ : ℕ → ℕ) (X : Ω → ℝ → RealMode → ℝ) (Z : Ω → C(Window T,Spectrum))
        (Y : Ω → Fin 3 → Paths H T),
      StrictMono φ ∧ StationaryConvolution P B a d hn X ∧
      StronglyMeasurable Z ∧ (∀ t : Window T, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val)) ∧
      Limits P H (1/8) 0 (wickScale a d ν) Z Y ∧
      ∀ᵐ w ∂P, LinearReference ht.le H M ν (noisePath ht.le (scaled B a d) w)
        (viewPath (Y w 0)) ∧ ∀ p, ∃! R, ShiftedEquation ht.le ρ M (wickScale a d ν)
          ν A (d^2/(6*a)) φ p (viewPath (Y w 0)) R := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,F,_⟩ := fixed_mean H M A ha hd hn (Or.inl rfl)
  let E := F.atTime T ht.le
  obtain ⟨X,Z,Y,hx,hm,hz,hy,hr⟩ := hb.shifted ha hd ht (by positivity) E
  refine ⟨_,X,Z,Y,E.G.seq,hx,hm,hz,hy,?_⟩
  filter_upwards [hr] with w hw
  exact ⟨hw.1,fun p => ⟨_,(hw.2 p _).mpr rfl,fun R => (hw.2 p R).mp⟩⟩

end Kawasaki.Convolution

