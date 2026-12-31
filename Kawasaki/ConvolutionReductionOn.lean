import Kawasaki.ConvolutionJointPowers
import Kawasaki.ConvolutionCentered
import Kawasaki.ConvolutionFullExtension

/-! The critical reduction on a probability space carrying a lift of the original noise. -/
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
variable {κ : ℝ} {V : Ω → Fin 3 → C(Window T,Little H (-κ))}
variable {W : Type} [m : MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {𝓕 : Filtration ℝ m} {G : RealMode → ℝ → W → ℝ} {S : FieldVersions H W} 
  {J₂ J₃ : W × ℝ → Rough H} {τ : Ω → W}

structure ReductionOn (P : Measure Ω) (τ : Ω → W) (S : FieldVersions H W)
    (J₃ : W × ℝ → Rough H) (B : RealMode → ℝ → Ω → ℝ)
    (ht : 0 ≤ T) (M a d ν A χ : ℝ) (φ : ℕ → ℕ) (Z : Ω → C(Window T,Spectrum))
    (Y : Ω → Fin 3 → Paths H T) (V : Ω → Fin 3 → C(Window T,Little H (-κ))) : Prop where
  seq : StrictMono φ
  rough : Limits P H (1/8) 0 (wickScale a d ν) Z Y
  strong : Limits P H κ 0 (wickScale a d ν) Z V
  paths : ∀ᵐ w ∂P, centeredPath (viewPath (Y w 0)) = Z w ∧
    Reduction ht M (wickScale a d ν) ν A χ φ (state (S.initial (τ w)))
      (noisePath ht (scaled B a d) w) (viewPath (sample T S (τ w))) (viewPath (Y w 0)) (Y w)
      (Comparison.extend ht (sample T S (τ w))) (fun r => J₃ (τ w,r)) (V w)

theorem TwoSided.reduce (hb : TwoSided P B)
    (h : WindowSolution μ 𝓕 S M a d ν A χ T J₂ J₃)
    (ha : 0 < a) (hd : 0 < d) (hn : 0 < ν) (hc : 0 < χ) (ht : 0 < T)
    (hk : 0 < κ) (hk' : κ < 1)
    (hg : DiagonalBracket μ 𝓕 T G (fun i => 1/(a*d^2)*rate i))
    (hG : DrivenBy μ S J₃ ν A χ T G) (hm : MeasurePreserving τ P μ)
    (hp : ∀ᵐ w ∂P, noisePath ht.le (scaled B a d) w = noisePath ht.le G (τ w)) :
    ∃ X Z Y V φ, StationaryConvolution P B a d hn X ∧
      (∀ t : Window T, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val)) ∧
      ReductionOn (κ := κ) P τ S J₃ B ht.le M a d ν A χ φ Z Y V := by
  obtain ⟨X,hx⟩ := hb.convolution ha hd hn
  obtain ⟨Z,_,hz,hw⟩ := hx.wick 0 T ht
  obtain ⟨Y,hy⟩ := hw H (1/8) (by norm_num) (by norm_num)
  obtain ⟨V,hv⟩ := hw H κ hk hk'
  have hz' : ∀ t : Window T, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val) := by simpa using hz
  obtain ⟨φ,hφ,he⟩ := hy.common_cutoffs hv (hx.increments.real hb ht.le hz') strictMono_id
  obtain ⟨ψ,hψ,hs⟩ := sample_refine h ht.le hc hφ hg hG
  refine ⟨X,Z,Y,V,φ ∘ ψ,hx,hz',hφ.comp hψ,hy,hv,?_⟩
  filter_upwards [hx.centered hb ht M hz' hy.first,he,hm.quasiMeasurePreserving.ae hs,hp]
    with w hL hw' hs' hp'
  refine ⟨hw'.1,?_⟩
  rw [hp'] at hL ⊢
  exact hs'.1.reduction hn hc (hφ.comp hψ) hs'.2 hL
    (fun j => (hw'.2.1 j).comp hψ.tendsto_atTop)
    (fun j => (hw'.2.2 j).comp hψ.tendsto_atTop)

end Kawasaki.Convolution

