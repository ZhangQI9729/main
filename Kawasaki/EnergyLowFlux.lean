import Kawasaki.EnergyLowCubic

/-! A common coercive inequality for the rough lower powers, the linear forcing and the cubic. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {k : Frequency}
    {M a d ν A χ s t T : ℝ} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {N : ℕ} {f g v w z u r x y : Grid N → ℝ} {C D F R Z : ℝ} {B P U G L E : ℝ}
open Auxiliary (cx gn)

def linearBudget (C ν A R : ℝ) := 64/ν*(A*(C*R))^2
def noiseScale (C ν χ R : ℝ) := 1 + threshold C ν χ * R

theorem Dual.linear_budget (h : Dual ρ C) (hN : 16 ≤ N) (hn : 0 < ν)
    (v : Grid N → ℝ) (hz : size ρ z ≤ R) (A : ℝ) :
    2*A*dot v z ≤ ν/64*one v^2 + linearBudget C ν A R := by
  have hl := (h.linear N hN v z).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz h.pos.le) (one_nonneg _))
  have he : A*dot v z ≤ |A| *(C*R*one v) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hl (abs_nonneg _))
  have hb := div_nonneg (sq_nonneg (ν*one v-64*(|A| *(C*R))))
    (show 0 ≤ 64*ν by positivity)
  rw [sub_sq,mul_pow (64:ℝ),mul_pow |A|,sq_abs] at hb
  rw [linearBudget]
  field_simp at hb ⊢
  linarith only [hb,mul_le_mul_of_nonneg_left he hn.le]

theorem Dual.low_flux (h : Dual ρ C) (hN : 16 ≤ N) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hv : two v^4 ≤ D*one v^2) (hw : two w^4 ≤ D*one w^2) (hi : 0 ≤ D)
    (hsub : w = x-z) (hz : size ρ z ≤ R) (hu : size ρ (poly 2 t z) ≤ R)
    (hf : size ρ (poly 3 t z) ≤ R) (A : ℝ) :
    2*A*dot v z - 2*χ*dot v (poly 3 t x) + χ/4*two (w*w)^2 ≤
      ν/16*(one v^2+one w^2+(noiseScale C ν χ R)^16*D) +
      χ*two ((v-w)*(v-w))^2 + linearBudget C ν A R + linearBudget C ν (-χ) R := by
  have hR := (size_nonneg _ _).trans hz
  have ht := zero_le_one.trans (threshold_ge h.pos hn hc)
  let P := noiseScale C ν χ R
  have hP : 1 ≤ P := le_add_of_nonneg_right (mul_nonneg ht hR)
  have he := h.mixed_charge hN hn hc hv hw hi hz hu hP (le_add_of_nonneg_left zero_le_one)
  obtain ⟨hn',hc'⟩ := fraction_split hn hc
  have h₁ := mul_le_mul_of_nonneg_right hn'
    (show 0 ≤ one v^2 + one w^2 + P^16*D by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hc'
    (show 0 ≤ two (v*w)^2 + two (w*w)^2 by positivity)
  have hl := h.linear_budget hN hn v hz A
  have hf' := h.linear_budget hN hn v hf (-χ)
  have hb := mul_le_mul_of_nonneg_left (low_cube v w) hc
  rw [low_expand hsub]
  unfold roughBill at he
  unfold P at he h₁
  linarith only [he,h₁,h₂,hl,hf',hb,
    mul_le_mul_of_nonneg_left (neg_le_abs (dot (v*w*w) z)) hc,
    mul_le_mul_of_nonneg_left (neg_le_abs (dot (v*w) (poly 2 t z))) hc,
    mul_nonneg hn.le (sq_nonneg (one w)),
    show 0 ≤ ν*noiseScale C ν χ R^16*D by positivity]

end Kawasaki.Energy

