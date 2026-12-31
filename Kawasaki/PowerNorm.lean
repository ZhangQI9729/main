import Kawasaki.MomentSum

/-! Elementary comparisons between real moments of different orders.
The probability space need not be a completed measure space. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω E : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] {F : Ω → E} {p n : ℕ} {r C : ℝ}

omit [IsProbabilityMeasure P] in
theorem AllLp.power_norm (h : AllLp P F) (hp : 0 < p) :
    (lpNorm F p P)^p = ∫ x, ‖F x‖^p ∂P := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by finiteness)
    h.integrable.aestronglyMeasurable, ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast]
  exact rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) hp.ne'

omit [IsProbabilityMeasure P] in
theorem AllLp.real_norm (h : AllLp P F) (hr : 0 < r) :
    (lpNorm F (ENNReal.ofReal r) P)^r = ∫ x, ‖F x‖^r ∂P := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by finiteness)
    h.integrable.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le,
    ← Real.rpow_mul (integral_nonneg fun _ => by positivity),inv_mul_cancel₀ hr.ne',Real.rpow_one]

theorem AllLp.lower_exponent (h : AllLp P F) (hr : 0 < r) (hp : r ≤ p)
    (hc : lpNorm F p P ≤ C) :
    (∫ x, ‖F x‖^r ∂P) ≤ C^r := by
  rw [← h.real_norm hr]
  have ha := h.integrable.aestronglyMeasurable
  have he : ENNReal.ofReal r ≤ (p:ℝ≥0∞) := by
    simpa using ENNReal.ofReal_le_ofReal hp
  refine Real.rpow_le_rpow lpNorm_nonneg (le_trans ?_ hc) hr.le
  rw [← toReal_eLpNorm ha,← toReal_eLpNorm ha]
  exact ENNReal.toReal_mono (h p (by finiteness)).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le he ha)

def portion (C : ℝ) (p n : ℕ) := C^((p:ℝ)⁻¹) * ((n:ℝ)+1)^2 *
  (((4:ℝ)⁻¹)^((p:ℝ)⁻¹))^n

theorem portion_nonneg (hc : 0 ≤ C) (p n : ℕ) : 0 ≤ portion C p n := by
  unfold portion; positivity

theorem portion_summable (C : ℝ) (hp : 0 < p) : Summable (portion C p) := by
  let r := ((4:ℝ)⁻¹)^((p:ℝ)⁻¹)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < r by unfold r; positivity)]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hs := (((summable_pow_mul_geometric_of_norm_lt_one 2 hr).add
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left 2)).add
      (summable_geometric_of_norm_lt_one hr)).mul_left (C^((p:ℝ)⁻¹))
  exact hs.congr fun n => by unfold portion; dsimp [r]; ring

theorem portion_pow (hc : 0 ≤ C) (hp : 0 < p) (n : ℕ) :
    (portion C p n)^p = C * ((n:ℝ)+1)^(2*p) * ((4:ℝ)⁻¹)^n := by
  rw [portion,mul_pow,mul_pow,Real.rpow_inv_natCast_pow hc hp.ne',← pow_mul,← pow_mul,
    Nat.mul_comm n,pow_mul _ p,Real.rpow_inv_natCast_pow (by norm_num) hp.ne']

end Kawasaki
