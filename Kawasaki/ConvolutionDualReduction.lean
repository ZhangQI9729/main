import Kawasaki.ConvolutionMartingaleReduction
import Kawasaki.DistributionWindowLaw
import Kawasaki.WindowProblem

/-! Step 2 for the original distribution-valued martingale problem on one window. -/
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
open TorusDist
variable {F : ℝ → W → ClassicalDual}

theorem _root_.Kawasaki.DistributionWindow.reduction
    (h : DistributionWindow μ 𝓕 F M a d ν A χ T J₂ J₃)
    (ha : 0 < a) (hd : 0 < d) (hn : 0 < ν) (hc : 0 < χ) (ht : 0 < T)
    (hk : 0 < κ) (hk' : κ < 1/2) :
    ∃ S : FieldVersions H W, (∀ᵐ w ∂μ, ∀ t ∈ Icc 0 T, S.asDual t w = F t w) ∧
      Reduced μ S J₃ (DistributionWindow.coordinates F J₃ ν A χ) ht M a d hn A χ hk hk' := by
  obtain ⟨S,he,hw,hg⟩ := h.lift ht.le hc.le
  exact ⟨S,he,hw.reduction ha hd hn hc ht hk hk'
    (hg.mono fun _ hw i => hw (probe i))⟩

theorem _root_.Kawasaki.WindowProblem.critical_reduction
    (h : WindowProblem H μ 𝓕 F M a d ν A χ T)
    (ha : 0 < a) (hd : 0 < d) (hn : 0 < ν) (hc : 0 < χ) (ht : 0 < T)
    (hk : 0 < κ) (hk' : κ < 1/2) :
    ∃ (S : FieldVersions H W) (J₂ J₃ : W × ℝ → Rough H),
      DistributionWindow μ 𝓕 F M a d ν A χ T J₂ J₃ ∧
      (∀ᵐ w ∂μ, ∀ t ∈ Icc 0 T, S.asDual t w = F t w) ∧
      Reduced μ S J₃ (DistributionWindow.coordinates F J₃ ν A χ) ht M a d hn A χ hk hk' := by
  obtain ⟨J₂,J₃,hj⟩ := h.realize ht.le hc.le
  obtain ⟨S,he,hw⟩ := hj.reduction ha hd hn hc ht hk hk'
  exact ⟨S,J₂,J₃,hj,he,hw⟩

end Kawasaki.Convolution

