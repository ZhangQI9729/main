import Kawasaki.SummedDamping

/-! From L⁸ in time at regularity -1/8 to a uniform bound at
regularity 1/4 for the zero-initial-data difference. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
open Finset
variable {F : ℝ → Spectrum} {z : Spectrum} {f : ℝ → ℝ} {r T : ℝ}

def gain (ν : ℝ) := 80*π^2 * (ν⁻¹)^((7:ℝ)/8)

theorem gain_pos (hν : 0 < ν) : 0 < gain ν := by unfold gain; positivity

theorem exponent_sum {w : ℝ} (hw : 0 < w) :
    w^((1:ℝ)/4)*w^2*w*w^((1:ℝ)/8)*((w^4)⁻¹)^((7:ℝ)/8) = w^(-(1:ℝ)/8) := by
  rw [Real.inv_rpow (by positivity),← Real.rpow_natCast_mul hw.le,
    ← Real.rpow_neg hw.le,← Real.rpow_two,← Real.rpow_add hw]
  conv_lhs =>
    lhs; lhs; rhs
    rw [← Real.rpow_one w]
  rw [← Real.rpow_add hw,← Real.rpow_add hw,← Real.rpow_add hw]
  norm_num

theorem gain_bound (hν : 0 < ν) (j : ℕ) :
    dyadicWeight (1/4) j * (rateCost j * (bandCost j * ((ν*width j^4)⁻¹)^((7:ℝ)/8))) ≤
      gain ν := by
  have hw := width_pos j
  rw [rateCost,bandCost,mul_inv,Real.mul_rpow (by positivity) (by positivity),
    weight_rpow,weight_rpow]
  change width j ^ ((1:ℝ)/4) * _ ≤ _
  apply le_trans _ (mul_le_of_le_one_right (gain_pos hν).le
    (Real.rpow_le_one_of_one_le_of_nonpos (width_ge j) (by norm_num : -(1:ℝ)/8 ≤ 0)))
  rw [← exponent_sum hw]
  unfold gain width
  exact le_of_eq (by ring)

theorem positive_gain (h : Cutoff ρ) (hν : 0 < ν) (ht : 0 ≤ t)
    (he : MildBound ν t z F) (hi : ∀ k, Integrable (fun r => F r k) (timeLaw t))
    (hf : MemLp f 8 (timeLaw t)) (hb : ∀ r, BesovBound ρ roughOrder (F r) (f r)) :
    BesovBound ρ (1/4) z (gain ν * eighth f t) := by
  intro j
  have hw := width_pos j
  have h₁ := rateCost_pos j
  have h₂ := bandCost_pos j
  have h₃ := weight_pos (1/4) j
  have hh := relax_holder (show 0 < ν*width j^4 by positivity) ht hf (fun r => (hb r).nonneg)
  have hs := damped_sum h hν.le j he hi (hf.integrable (by norm_num)) hb
  refine (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh h₂.le) h₁.le)) h₃.le).trans ?_
  rw [← mul_assoc (bandCost j),← mul_assoc (rateCost j),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (gain_bound hν j) (eighth_nonneg _ _)

end Kawasaki.Comparison

