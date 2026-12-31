import Kawasaki.PowerControl

/-! A bound uniform over all bounded predictable marks dominated
by the same (possibly unbounded) integrand. -/
open MeasureTheory Real Filter
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F G : Marked Ω I}
    [MeasurableSpace I] [MeasurableSingletonClass I] {a b C L p : ℝ}

def mixedCost (μ : Measure Ω) (a b L : ℝ) (F : Marked Ω I) (p : ℝ) :=
  maximalCost p * ((∫ d, markMoment μ a F p d ^ (2/p) ∂control I a b L)^(p/2)
    + ∫ d, markMoment μ a F p d ∂control I a b L)

namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I) [Nonempty S] [IsProbabilityMeasure μ]

theorem mark_comparison (hg : PredictableMark h.past a G) (hc : 0 ≤ C) (hb : MarkBound G C)
    (hr : ℓ.Runs a) (hab : a ≤ b) (hp : 2 ≤ p) (hL : 0 ≤ L)
    (hd : J.Dominates X μ label a b L) (he : MarkLp μ a b L F p)
    (hle : ∀ t w i, |G t w i| ≤ |F t w i|) :
    (∫ w, peak (h.compensated label G a) a b w ^ p ∂μ) ≤ mixedCost μ a b L F p := by
  have h0 : 0 ≤ p := by linarith
  have h1 := h.power_control label hg hb hL hd he hle (by norm_num : (0:ℝ) ≤ 2)
    (by linarith : 1 ≤ p/2) (by ring) (by rw [inv_div]; exact he.mixed hp)
  have h2 := h.power_control label hg hb hL hd he hle h0 (le_refl 1)
    (by ring) (by simpa only [inv_one,rpow_one] using he.moment)
  have eq : powerMark 2 G = fun t w i => G t w i ^ 2 := by
    funext t w i
    simp [powerMark]
  rw [eq,← variation,inv_div] at h1
  simp only [inv_one,rpow_one] at h2
  have ht : 0 ≤ ∫ d, markMoment μ a F p d ∂control I a b L :=
    integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  have ht' : 0 ≤ ∫ d, markMoment μ a F p d ^ (2/p) ∂control I a b L :=
    integral_nonneg fun _ => rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hj := jumpCost_pos hp
  apply (h.mark_maximal label hg hc hb hr hab hp).trans
  rw [mixedCost,mul_add]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ht))

end Chain
end Kawasaki.JumpSystem
