import Kawasaki.EnergyScale

/-! The positive quartic and mixed squares from the translated Wick cubic. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {N : ℕ} {f g v w z u r x y : Grid N → ℝ} {C D F R Z : ℝ} {B P U G L E : ℝ}
open Auxiliary (cx gn)

theorem charge {p c b : ℝ} (hn : 0 < ν) (hc : 0 ≤ χ) (hC : 0 < C)
    (hp : 0 < p) (hb0 : 0 ≤ b) (hb : threshold C ν χ * b ≤ p) (he : p*|c| ≤ C*b*E^2) :
    6*χ*|c| ≤ fraction ν χ*E^2 := by
  obtain ⟨h,_,_,hl⟩ := fraction_bounds hC hn hc
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 6*χ)).trans
  calc
    _ = 6*χ*C*(b*E^2) := by ring
    _ ≤ fraction ν χ*threshold C ν χ*(b*E^2) :=
      mul_le_mul_of_nonneg_right hl (mul_nonneg hb0 (sq_nonneg _))
    _ = (threshold C ν χ*b)*(fraction ν χ*E^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)

theorem Dual.rough_cost (h : Dual ρ C) (hn : 0 < ν) (hc : 0 ≤ χ) (hN : 16 ≤ N)
    (z u : Grid N → ℝ) (hG : 0 ≤ G) (hi : 0 ≤ D) (hint : two w ^ 4 ≤ D * one w ^ 2)
    (hv : v = w ∨ one v ^ 2 ≤ G) :
    -3*χ*dot (w*w) u - 3*χ*dot (v*w*w) z ≤
      fraction ν χ * (one w^2 + two (v*w)^2 +
        penalty (threshold C ν χ) (size ρ z) (size ρ u) G*D) := by
  obtain ⟨P,hP,hp,hz,hu,hg⟩ := scale_exists (threshold_ge h.pos hn hc)
    (size ρ z) (size ρ u) hG
  obtain ⟨E,hE,hw,he,he'⟩ := budget hP hi hint v
  have ht : v = w ∨ one v ≤ P^8 := hv.imp_right fun hi =>
    le_of_sq_le_sq ((hi.trans hg).trans_eq (by rw [← pow_mul])) (by positivity)
  have ha := charge hn hc h.pos (zero_lt_one.trans_le hP) (size_nonneg _ _) hz (h.third hN z hP hw he he' ht)
  have hb := charge hn hc h.pos (by positivity : 0 < P^2) (size_nonneg _ _) hu (h.square hN u hP hw he)
  rw [← hp,← hE]
  linarith [mul_le_mul_of_nonneg_left (neg_le_abs (dot (w*w) u)) hc,
    mul_le_mul_of_nonneg_left (neg_le_abs (dot (v*w*w) z)) hc]

def poly (m : ℕ) (t : ℝ) (f : Grid N → ℝ) (x : Grid N) := Kawasaki.H m (f x) t

theorem cubic_expansion (hw : w = x-y) (hv : v = (x-z)+(y-z)) (t : ℝ) :
    dot w (poly 3 t x - poly 3 t y) =
      3*dot (w*w) (poly 2 t z) + 3*dot (v*w*w) z +
      3/4*two (v*w)^2 + 1/4*two (w*w)^2 := by
  rw [two_sq,two_sq,hw,hv]
  simp only [dot,gridPair,mul_left_comm (3:ℝ) (mesh N ^ 2),
    mul_left_comm ((3:ℝ)/4) (mesh N ^ 2),mul_left_comm ((1:ℝ)/4) (mesh N ^ 2),
    ← mul_add, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,poly,H_three,H_two]
  ring

theorem Dual.cubic (h : Dual ρ C) (hn : 0 < ν) (hc : 0 ≤ χ) (hN : 16 ≤ N)
    (hw : w = x-y) (hv : v = (x-z)+(y-z)) (hG : 0 ≤ G) (hi : 0 ≤ D)
    (hint : two w ^ 4 ≤ D * one w ^ 2) (hg : v = w ∨ one v ^ 2 ≤ G) (t : ℝ) :
    -χ*dot w (poly 3 t x - poly 3 t y) + χ/4*two (w*w)^2 ≤
      ν/16 * (one w^2 + penalty (threshold C ν χ) (size ρ z) (size ρ (poly 2 t z)) G*D) := by
  have hu := h.rough_cost hn hc hN z (poly 2 t z) hG hi hint hg
  have hp := penalty_nn (K := threshold C ν χ) (size ρ z) (size ρ (poly 2 t z)) hG
  obtain ⟨_,ha,hb,_⟩ := fraction_bounds h.pos hn hc
  rw [cubic_expansion hw hv]
  linarith [mul_le_mul_of_nonneg_right ha
    (add_nonneg (sq_nonneg (one w)) (mul_nonneg hp hi)),
    mul_le_mul_of_nonneg_right hb (sq_nonneg (two (v*w))),
    mul_nonneg hc (sq_nonneg (two (v*w)))]

end Kawasaki.Energy

