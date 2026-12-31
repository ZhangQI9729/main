import Kawasaki.EnergyCubic

/-! A deterministic energy inequality including an arbitrary cutoff error. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {N : ℕ} {f g v w z u r x y : Grid N → ℝ} {C D F R Z : ℝ} {B P U G L E : ℝ}
open Auxiliary (cx gn)

theorem pay {x y e : ℝ} (hn : 0 < ν) (he : e ≤ x*y) :
    e ≤ ν/16 * x^2 + 4/ν * y^2 := by
  apply he.trans
  field_simp
  nlinarith [sq_nonneg (ν*x-8*y)]

theorem pay_linear (A : ℝ) (hn : 0 < ν) (hi : 0 ≤ D) (hint : two w ^ 4 ≤ D * one w ^ 2) :
    A*two w^2 ≤ ν/16*one w^2 + 4/ν*A^2*D := by
  have hh : two w^2 ≤ one w * √D := by
    apply le_of_sq_le_sq _ (mul_nonneg (one_nonneg _) (sqrt_nonneg _))
    rw [← pow_mul,mul_pow,sq_sqrt hi,mul_comm _ D]; exact hint
  have he : A*two w^2 ≤ one w * (|A| * √D) := by
    rw [mul_left_comm]; exact mul_le_mul (le_abs_self _) hh (sq_nonneg _) (abs_nonneg _)
  exact (pay hn he).trans_eq (by rw [mul_pow,sq_abs,sq_sqrt hi,mul_assoc (4/ν)])

theorem Dual.pay_error (h : Dual ρ C) (hn : 0 < ν) (hc : 0 ≤ χ) (hN : 16 ≤ N)
    (w r : Grid N → ℝ) :
    -χ * dot w r ≤ ν/16*one w^2 + 4/ν*(χ*C)^2 * size ρ r ^ 2 := by
  have he : -χ * dot w r ≤ one w * (χ*C*size ρ r) := by
    rw [neg_mul,← mul_neg]
    apply (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (h.linear N hN w r)) hc).trans_eq
    ring
  exact (pay hn he).trans_eq (by rw [mul_pow (χ*C),mul_assoc (4/ν)])

def factor (C ν A χ Z U G : ℝ) :=
  ν/16 * penalty (threshold C ν χ) Z U G + 4/ν * A^2

def loss (C ν χ : ℝ) := 4/ν*(χ*C)^2

theorem dot_add (w f g : Grid N → ℝ) : dot w (f+g) = dot w f + dot w g := by
  simp only [dot,gridPair,Pi.add_apply,mul_add,sum_add_distrib]

theorem Dual.coercive (h : Dual ρ C) (hn : 0 < ν) (hc : 0 ≤ χ) (hN : 16 ≤ N)
    (hw : w = x-y) (hv : v = (x-z)+(y-z)) (hG : 0 ≤ G) (hi : 0 ≤ D)
    (hint : two w ^ 4 ≤ D * one w ^ 2) (hg : v = w ∨ one v ^ 2 ≤ G)
    (hF : one w^2 ≤ 2*F) (t A : ℝ) (r : Grid N → ℝ) :
    -ν*F + A*two w^2 - χ*dot w (poly 3 t x - poly 3 t y + r) +
      ν/2*F + χ/4*two (w*w)^2 ≤
      factor C ν A χ (size ρ z) (size ρ (poly 2 t z)) G * D + loss C ν χ * size ρ r ^ 2 := by
  have he := h.cubic hn hc hN hw hv hG hi hint hg t
  rw [dot_add,factor,loss]
  linarith [pay_linear A hn hi hint,h.pay_error hn hc hN w r,
    mul_le_mul_of_nonneg_left hF hn.le,mul_nonneg hn.le (sq_nonneg (one w))]

end Kawasaki.Energy

