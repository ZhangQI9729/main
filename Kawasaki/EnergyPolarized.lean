import Kawasaki.EnergyQuadraticWork

/-! Polarization of the difference and the remaining mixed square. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {e u v z w f g x y : Grid N → ℝ}
  {M ν A χ T C D B K L t s : ℝ}
open Auxiliary (cx)
variable {r : Grid N → ℝ} {G Z U : ℝ}

theorem polarized (hw : w = x-y) (hv : v = (x-z)+(y-z)) (χ t : ℝ) :
    2*χ*dot e (poly 3 t x - poly 3 t y) =
    quadratic χ z (poly 2 t z) v w e + quadratic χ z (poly 2 t z) v w w -
      quadratic χ z (poly 2 t z) v w (e-w) := by
  simp only [quadratic,two_sq,dot,gridPair,← sum_sub_distrib,← sum_add_distrib,
    mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [hv,hw,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,poly,H_three,H_two]
  ring

theorem mixed_pair (hv : v = x+y) (hw : w = x-y) (r : Grid N → ℝ) :
    two (v*r)^2 + two (w*r)^2 = 2*(dot (x*x) (r*r) + dot (y*y) (r*r)) := by
  simp only [two_sq,hv,hw,dot,gridPair,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply]; ring

theorem mixed_pair_le (hv : v = x+y) (hw : w = x-y) (r : Grid N → ℝ) :
    two (v*r)^2 + two (w*r)^2 ≤ 2*((two (x*x)+two (y*y))*two (r*r)) := by
  rw [mixed_pair hv hw,add_mul (two (x*x))]
  exact mul_le_mul_of_nonneg_left (add_le_add
    ((le_abs_self _).trans (dot_norm _ _)) ((le_abs_self _).trans (dot_norm _ _))) (by norm_num)

theorem Dual.mixed_work (h : Dual ρ C) (hn : 0 < ν) (hc : 0 ≤ χ) (hN : 16 ≤ N)
    (hw : w = x-y) (hv : v = (x-z)+(y-z)) (hz : size ρ z ≤ Z)
    (hu : size ρ (poly 2 t z) ≤ U) (hg : one v^2 ≤ G)
    (hd : 0 ≤ D) (hi : two e^4 ≤ D*one e^2) (hi' : two w^4 ≤ D*one w^2)
    (he : two (e-w)^4 ≤ D*one (e-w)^2) :
    -2*χ*dot e (poly 3 t x - poly 3 t y) ≤
      ν/16*(one e^2+one w^2+one (e-w)^2+3*penalty (threshold C ν χ) Z U G*D)
      + 2*χ*((two ((x-z)*(x-z))+two ((y-z)*(y-z)))*two ((e-w)*(e-w))) := by
  have ha := (h.quadratic_bounds hn hc hN hz hu hg hd hi w).1
  have hb := (h.quadratic_bounds hn hc hN hz hu hg hd hi' w).1
  have hm := (h.quadratic_bounds hn hc hN hz hu hg hd he w).2
  have hp := mixed_pair_le hv (show w = (x-z)-(y-z) by rwa [sub_sub_sub_cancel_right]) (e-w)
  linarith [polarized (e := e) hw hv χ t,mul_le_mul_of_nonneg_left hp hc]

end Kawasaki.Energy

