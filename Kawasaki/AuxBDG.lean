import Kawasaki.AuxVariationRate
import Kawasaki.JumpBDG

/-! The upper bound Q/(n auxFloor) is valid on the entire sector,
including post-jump states. -/
open MeasureTheory Filter
noncomputable section
namespace Kawasaki.Kac
open JumpSystem
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Nonempty I] {β Q a b p : ℝ}
    {k : Kac I} {hQ : 0 ≤ Q} {m : ℤ}
    {hm : |m| ≤ (Fintype.card I : ℤ)} {hp : m ≡ (Fintype.card I : ℤ) [ZMOD 2]}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ → Ω → Config I}
    (h : Chain (k.auxStationary β hQ m hm hp) μ X)
    (hβ : |β| ≤ 2) (hm' : |(m:ℝ)/Fintype.card I| ≤ 1/2)
include h hβ hm'

def auxControl (I : Type) [Fintype I] (Q : ℝ) := Q / (Fintype.card I * auxFloor)

theorem aux_control (a b : ℝ) :
    (k.auxSystem β hQ).Dominates X μ exchangeMark a b (auxControl I Q) := by
  filter_upwards [stationary_sector (k := k) (β := β) h (fun _ => rfl) hm hp] with w hw t _
  have hs : |spinMean (X t w)| ≤ 1/2 := by rw [spinMean,(hw t).1]; exact hm'
  exact k.aux_intensity_le β hQ _ hβ hs

variable [MeasurableSpace I] [MeasurableSingletonClass I] {F : Marked Ω (I × I)}

theorem aux_bdg (hf : PredictableMark h.past a F) (hab : a ≤ b) (hp' : 2 ≤ p)
    (hq : 0 < Q) (he : MarkLp μ a b (auxControl I Q) F p) :
    MemLp (peak (h.compensated exchangeMark F a) a b) (ENNReal.ofReal p) μ ∧
    pSize μ p (peak (h.compensated exchangeMark F a) a b) ≤ (maximalCost p)^p⁻¹ *
      (√(∫ d, markSize μ a F p d ^ 2 ∂control (I × I) a b (auxControl I Q)) +
      (∫ d, markSize μ a F p d ^ p ∂control (I × I) a b (auxControl I Q))^p⁻¹) :=
  h.jump_bdg exchangeMark hf hab (fun _ _ => rfl) hp'
    (div_pos hq (mul_pos (by positivity) auxFloor_pos)) (aux_control h hβ hm' a b) he

end Kawasaki.Kac
