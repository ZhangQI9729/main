import Kawasaki.ConvolutionOriginal
import Kawasaki.SmoothProfiles

/-! §2. Wick powers of the stationary stochastic convolution driven by any two-sided cylindrical Brownian motion. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}
variable {f g : ℝ → ℝ} {u v : ℝ}
variable {B : RealMode → ℝ → Ω → ℝ} {ι : Type} [Fintype ι]
variable {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {B' : RealMode → ℝ → Ω' → ℝ} {n : ℕ}
open JumpSystem
open Finset hiding Ioc Icc Ioo Iic Ioi
variable {l m : ℕ}
variable {F : ℝ → Sample → RealMode → ℝ}
variable {X : Ω → ℝ → RealMode → ℝ}
variable {η : Isonormal Q SpaceTime} {ρ : Plane → ℝ} {H : Cutoff ρ}
  {Z : Ω → C(Window T,Spectrum)}
open scoped ComplexConjugate

/-- In each negative Sobolev norm the field with the specified Fourier coefficients is
the L² limit of the integrals over (u,t]. Each of those coefficients is determined by
the left-endpoint sums in the input Brownian motion. -/
def Improper (P : Measure Ω) (X : Ω → ℝ → RealMode → ℝ) (hν : 0 < ν) (s D : ℝ) :=
  ∃ (Y : ℝ → Ω → FourierL2) (h : Spatial P X s Y),
    (∀ t, HasSum (fun k => (1+omega k)^(-s)*freeVariance D k)
      (∫ w, ‖Y t w‖^2 ∂P)) ∧
    (∀ u t, u ≤ t → ∀ᵐ w ∂P, (finiteField hν Y u t w : Spectrum) =
      sobScaled (-s) (assemble 0 (fun i => interval X ν i u t w))) ∧
    ∀ t, Tendsto (fun u => h.truncated hν u t) atBot (𝓝 (h.integral t))

structure StationaryConvolution (P : Measure Ω) (B : RealMode → ℝ → Ω → ℝ)
    (a d : ℝ) (hν : 0 < ν) (X : Ω → ℝ → RealMode → ℝ) : Prop where
  measurable : Measurable X
  increments : LeftLimit P B a d ν X
  stationary : ∀ r : ℝ, P.map X = P.map (fun w t => X w (r+t))
  coordinates : ∀ t, MeasurePreserving (fun w => X w t) P (Quadratic.product (weight (wickScale a d ν)))
  variance : ∀ t k, (∫ w, ‖assemble 0 (X w t) k‖^2 ∂P) = freeVariance (wickScale a d ν) k
  improper : ∀ s : ℝ, 0 < s → Improper P X hν s (wickScale a d ν)
  wick : ∀ (M T : ℝ), 0 < T → ∃ Z : Ω → C(Window T,Spectrum),
    StronglyMeasurable Z ∧ (∀ t, ∀ᵐ w ∂P, Z w t = assemble M (X w t.val)) ∧
    ∀ {ρ : Plane → ℝ} (H : Cutoff ρ) (s : ℝ), 0 < s → s < 1 →
      ∃ Y, Limits P H s M (wickScale a d ν) Z Y

theorem TwoSided.convolution (hb : TwoSided P B) (ha : 0 < a) (hd : 0 < d)
    (hν : 0 < ν) :
    ∃ X, StationaryConvolution P B a d hν X := by
  obtain ⟨_,H⟩ := smooth_cutoff_exists
  obtain ⟨S,η,X,h,hi⟩ := hb.construct ha hd hν
  refine ⟨X,h.measurable,hi,h.stationary ha hd,h.marginal ha hd,h.variance ha hd,?_,?_⟩
  · intro s hs
    obtain ⟨Y,hy⟩ := h.spatial ha hd H hs
    exact ⟨Y,hy,h.trace ha hd hy,fun _ _ hut => hy.interval_modes hν hut,hy.convergence hν⟩
  intro M T hT
  obtain ⟨Z,hm,hz⟩ := h.path ha hd M hT
  exact ⟨Z,hm,hz,fun H _ hs hs' => h.limits ha hd hT hz hm H hs hs'⟩

end Kawasaki.Convolution

