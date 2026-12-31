import Kawasaki.EnergyUniformTail

/-! Both signs of the quadratic form for the Wick cubic derivative. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {e u v z w f g x y : Grid N → ℝ}
  {M ν A χ T C D B K L t s : ℝ}
open Auxiliary (cx)
variable {r : Grid N → ℝ} {G Z U : ℝ}

def quadratic (χ : ℝ) (z u v w r : Grid N → ℝ) :=
  3*χ*dot (r*r) u + 3*χ*dot (v*r*r) z + 3*χ/4*two (v*r)^2 + χ/4*two (w*r)^2

theorem Dual.quadratic_bounds (h : Dual ρ C) (hn : 0 < ν) (hc : 0 ≤ χ) (hN : 16 ≤ N)
    (hz : size ρ z ≤ Z) (hu : size ρ u ≤ U) (hv : one v^2 ≤ G)
    (hd : 0 ≤ D) (hint : two r^4 ≤ D*one r^2) (w : Grid N → ℝ) :
    let A := ν/16 * (one r^2 + penalty (threshold C ν χ) Z U G * D)
    (-A) ≤ quadratic χ z u v w r ∧
      quadratic χ z u v w r ≤ A + χ*(two (v*r)^2 + two (w*r)^2) := by
  have hG := (sq_nonneg _).trans hv
  obtain ⟨P,hP,hp,hz',hu',hg⟩ := scale_exists (threshold_ge h.pos hn hc) Z U hG
  obtain ⟨E,hE,hr,he,he'⟩ := budget hP hd hint v
  have ht : one v ≤ P^8 := le_of_sq_le_sq ((hv.trans hg).trans_eq (by rw [← pow_mul])) (by positivity)
  have htn := zero_le_one.trans (threshold_ge h.pos hn hc)
  have ha := charge hn hc h.pos (zero_lt_one.trans_le hP) (size_nonneg _ _)
    ((mul_le_mul_of_nonneg_left hz htn).trans hz') (h.third hN z hP hr he he' (Or.inr ht))
  have hb := charge hn hc h.pos (by positivity : 0 < P^2) (size_nonneg _ _)
    ((mul_le_mul_of_nonneg_left hu htn).trans hu') (h.square hN u hP hr he)
  obtain ⟨_,hl,hm,_⟩ := fraction_bounds h.pos hn hc
  have hi := mul_le_mul_of_nonneg_right hl
    (add_nonneg (sq_nonneg (one r)) (mul_nonneg (show 0 ≤ P^16 by positivity) hd))
  have hj := mul_le_mul_of_nonneg_right hm (sq_nonneg (two (v*r)))
  have hk := mul_nonneg hc (sq_nonneg (two (w*r)))
  rw [← hp]
  dsimp only [quadratic]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (neg_le_abs (dot (r*r) u)) hc,
      mul_le_mul_of_nonneg_left (neg_le_abs (dot (v*r*r) z)) hc,
      mul_nonneg hc (sq_nonneg (two (v*r))),congrArg (fraction ν χ * ·) hE]
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (dot (r*r) u)) hc,
    mul_le_mul_of_nonneg_left (le_abs_self (dot (v*r*r) z)) hc,congrArg (fraction ν χ * ·) hE]

end Kawasaki.Energy

