import Kawasaki.MildHeatBlock

/-! Balance of parabolic damping and gain of spatial regularity in the unforced term. -/
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
open Finset
variable {F : ℝ → Spectrum} {z : Spectrum} {f : ℝ → ℝ} {r T : ℝ}

variable {P g : Plane → ℝ} {c d γ : ℝ} {L : ℝ} {m : ℕ}
open scoped ComplexConjugate

theorem exp_rpow_le_one (ht : 0 ≤ t) (hb : b ∈ Icc (0:ℝ) 1) :
    t^b * exp (-t) ≤ 1 := by
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  rcases le_total t 1 with h|h
  · exact (Real.rpow_le_one ht h hb.1).trans (Real.one_le_exp_iff.mpr ht)
  exact (Real.rpow_le_rpow_of_exponent_le h hb.2).trans
    (by rw [Real.rpow_one]; linarith [Real.add_one_le_exp t])

theorem free_scale (hν : 0 < ν) (ht : 0 < t) (hb : b ∈ Icc (0:ℝ) 1)
    (ha : a+1/8 = 4*b) (j : ℕ) :
    dyadicWeight a j * heatCost 0 j (ν*t) * dyadicWeight (1/8) j ≤ (ν/2)^(-b)*t^(-b) := by
  have hw := width_pos j
  let w := width j
  have hp : 0 < w := hw
  have hh := exp_rpow_le_one (by positivity : 0 ≤ w^4*(ν/2)*t) hb
  rw [Real.mul_rpow (by positivity) ht.le,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hw.le,show ((4:ℕ):ℝ)*b = a+1/8 by rw [ha]; norm_num] at hh
  rw [heatCost,pow_zero,one_mul,mul_right_comm,← weight_add,weight_rpow,
    Real.rpow_neg (by positivity),Real.rpow_neg ht.le,← mul_inv,
    ← one_div,le_div_iff₀ (by positivity)]
  change w^(a+1/8) * exp (-(w^4)*(ν*t/2)) * _ ≤ _
  rw [show -(w^4)*(ν*t/2) = -(w^4*(ν/2)*t) by ring]
  unfold w at *
  exact (le_of_eq (by ring)).trans hh

end Kawasaki.Comparison

