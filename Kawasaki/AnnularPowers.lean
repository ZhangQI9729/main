import Kawasaki.DefectSeries

/-! Power comparisons for the last convolution term and the nonlinear
Taylor error. -/
open Filter Real
open scoped Topology
noncomputable section
namespace Kawasaki
variable {g b ε : ℝ}

def annularExponent (b : ℝ) := 3*(1-b)/2

theorem annularError_pos (hg : 0 < g) (hb : 1/2 ≤ b) (hε : 0 < ε) (h1 : ε ≤ 1) :
    0 < annularError g b ε := by
  have := annulus_pos hb hε h1
  unfold annularError rangeParam
  positivity

theorem annularError_upper (hg : 0 < g) (hb : 1/2 ≤ b) (he : 0 < ε) (h1 : ε ≤ 1) :
    annularError g b ε ≤ (2/g)^2 * ε ^ annularExponent b := by
  have hx := range_annulus_lower he h1 hb hg
  rw [annularError]
  apply (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hx 2)).trans
  rw [mul_pow, ← Real.rpow_mul_natCast he.le, show -(3*(1-b)/4)*(↑(2:ℕ):ℝ) =
    - annularExponent b by unfold annularExponent; push_cast; ring, Real.rpow_neg he.le]
  exact le_of_eq (by field_simp)

theorem annularError_lower (hg : 0 < g) (hb : 1/2 ≤ b) (he : 0 < ε) (h1 : ε ≤ 1) :
    ε ^ annularExponent b ≤ g^2 * annularError g b ε := by
  have ha := annulus_pos hb he h1
  have hγ : 0 < rangeParam g b ε := by unfold rangeParam; positivity
  have hL : (annulus b ε:ℝ) ≤ ε ^ (-(3+b)/4) := Nat.floor_le (by positivity)
  rw [annularError, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hL hγ.le) 2) (by positivity : 0 ≤ ε ^ annularExponent b))
  rw [rangeParam, mul_assoc g, ← Real.rpow_add he, mul_pow, ← Real.rpow_mul_natCast he.le,
    mul_left_comm, ← Real.rpow_add he,
    show annularExponent b + (b+ -(3+b)/4) * (↑(2:ℕ):ℝ) = 0 by
      unfold annularExponent; push_cast; ring, Real.rpow_zero, mul_one]

theorem range_sq_annular (hg : 0 < g) (hb : 1/2 ≤ b) (he : 0 < ε) (h1 : ε ≤ 1) :
    rangeParam g b ε ^ 2 ≤ g^4 * annularError g b ε := by
  rw [rangeParam, mul_pow, ← Real.rpow_mul_natCast he.le,
    show g^4 = g^2*g^2 by ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_ge he h1 (by
    unfold annularExponent; push_cast; linarith : annularExponent b ≤ b * (↑(2:ℕ):ℝ))).trans
    (annularError_lower hg hb he h1)) (sq_nonneg _)

theorem annular_order (hg : 0 < g) (hb : 1/2 ≤ b) (hb' : b < 1) :
    ∃ m : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      annularError g b ε ^ m ≤ D * rangeParam g b ε := by
  have ha : 0 < annularExponent b := by unfold annularExponent; linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (b / annularExponent b)
  refine ⟨m, ((2/g)^2)^m/g, by positivity, ?_⟩
  intro ε he h1
  refine (pow_le_pow_left₀ (annularError_pos hg hb he h1).le
    (annularError_upper hg hb he h1) m).trans ?_
  rw [mul_pow, ← Real.rpow_mul_natCast he.le, rangeParam, ← mul_assoc, div_mul_cancel₀ _ hg.ne']
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge he h1
    ((div_lt_iff₀' ha).mp hm).le) (by positivity)

end Kawasaki
