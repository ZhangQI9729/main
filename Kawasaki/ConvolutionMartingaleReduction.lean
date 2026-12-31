import Kawasaki.ConvolutionLocalIdentification
import Kawasaki.EnergyEnhancedDifference

/-! Stationary OU decomposition for any critical martingale solution, including its full local cutoff limit. -/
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
open Wick
variable {ht : 0 ≤ T} {δ : ℝ}
  {U : Ω → C(Icc δ T,Little H (1/2))}

def Reduced (μ : Measure W) (S : FieldVersions H W) (J₃ : W × ℝ → Rough H)
    (G : RealMode → ℝ → W → ℝ) (ht : 0 < T) (M a d : ℝ) (hn : 0 < ν) (A χ : ℝ)
    (hk : 0 < κ) (hk' : κ < 1/2) :=
  ∃ (I : Set SpaceTime) (B : RealMode → ℝ → W × (I → ℝ) → ℝ)
      (R : RealMode → ℝ → (I → ℝ) → ℝ)
      (X : W × (I → ℝ) → ℝ → RealMode → ℝ) (Z : W × (I → ℝ) → C(Window T,Spectrum))
      (Y : W × (I → ℝ) → Fin 3 → Paths H T)
      (V : W × (I → ℝ) → Fin 3 → C(Window T,Little H (-κ))) (φ : ℕ → ℕ),
    let P := μ.prod (NormalCoordinates.law I)
    TwoSided P B ∧ TwoSided (NormalCoordinates.law I) R ∧
    (∀ᵐ z ∂P, (∀ i t, t ≤ 0 → B i t z = R i t z.2) ∧
      ∀ i t, t ∈ Icc 0 T → scaled B a d i t z = G i t z.1) ∧
    StationaryConvolution P B a d hn X ∧
    (∀ t : Window T, ∀ᵐ w ∂P, Z w t = assemble 0 (X w t.val)) ∧
    ReductionOn P Prod.fst S J₃ B ht.le M a d ν A χ φ Z Y V ∧
    ∀ δ (hs : 0 < δ), LocalCube P Prod.fst S J₃ T (wickScale a d ν) hs hk hk' Z V

theorem _root_.Kawasaki.Comparison.WindowSolution.reduction
    (h : WindowSolution μ 𝓕 S M a d ν A χ T J₂ J₃)
    (ha : 0 < a) (hd : 0 < d) (hn : 0 < ν) (hc : 0 < χ) (ht : 0 < T)
    (hk : 0 < κ) (hk' : κ < 1/2) (hG : DrivenBy μ S J₃ ν A χ T G) :
    Reduced μ S J₃ G ht M a d hn A χ hk hk' := by
  obtain ⟨N,hN,he⟩ := h.drivers
  obtain ⟨I,⟨ξ⟩⟩ := NormalCoordinates.exists_isonormal SpaceTime
  obtain ⟨B,R,hb,hr,hp⟩ := full_extension ha hd ht.le hN ξ
  have hm := measurePreserving_fst (μ := μ) (ν := NormalCoordinates.law I)
  obtain ⟨X,Z,Y,V,φ,hx,hz,hu⟩ := hb.reduce h ha hd hn hc ht hk (by linarith) hN he hm
    (hp.mono fun _ hw => hw.2.2)
  refine ⟨I,B,R,X,Z,Y,V,φ,hb,hr,?_,hx,hz,hu,fun _ hs => hu.cubic measurable_fst hs hk hk'⟩
  filter_upwards [hp,hm.quasiMeasurePreserving.ae he,hm.quasiMeasurePreserving.ae hG]
    with w hw he' hg'
  exact ⟨hw.1,fun i t ht => (hw.2.1 i t ht).trans ((he' i t ht).trans (hg' i t ht).symm)⟩

end Kawasaki.Convolution

