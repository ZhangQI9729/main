import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Hyperbolic tangent estimates used in §§3–6. -/
open Real Set
noncomputable section
namespace Kawasaki

def slopeMin (M : ℝ) := 1 / cosh M ^ 2

theorem slopeMin_pos (M : ℝ) : 0 < slopeMin M :=
  div_pos one_pos (pow_pos (cosh_pos _) _)

theorem tanh_slope_eq (x : ℝ) : 1 - tanh x ^ 2 = slopeMin x := by
  rw [tanh_eq_sinh_div_cosh, div_pow, slopeMin]
  have h := cosh_pos x
  field_simp
  linarith [cosh_sq_sub_sinh_sq x]

theorem tanh_deriv (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  rw [← sq, ← sq, cosh_sq_sub_sinh_sq] at h
  rw [tanh_slope_eq, show tanh = sinh / cosh from funext tanh_eq_sinh_div_cosh]
  exact h

theorem tanh_cont : Continuous tanh :=
  continuous_iff_continuousAt.mpr fun x => (tanh_deriv x).continuousAt

theorem tanh_strict : StrictMono tanh := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(tanh_deriv x).deriv, tanh_slope_eq]
  exact slopeMin_pos _

private theorem slope_ordered {x y : ℝ} (h : x < y) :
    ∃ z, |z| ≤ max |x| |y| ∧ tanh y - tanh x = (1 - tanh z ^ 2) * (y-x) := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope tanh (fun t => 1 - tanh t ^ 2) h
    tanh_cont.continuousOn (fun t _ => tanh_deriv t)
  exact ⟨z, abs_le.mpr ⟨by linarith [hz.1, neg_le_abs x, le_max_left |x| |y|],
    hz.2.le.trans ((le_abs_self _).trans (le_max_right _ _))⟩,
    ((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩

theorem tanh_slope (x y : ℝ) :
    ∃ z, |z| ≤ max |x| |y| ∧ tanh x - tanh y = (1 - tanh z ^ 2) * (x-y) := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨z,hz,he⟩ := slope_ordered h
    exact ⟨z,hz,by linarith⟩
  · exact ⟨x, le_max_left _ _, by rw [h]; ring⟩
  · rw [max_comm]
    exact slope_ordered h

theorem tanh_lip (x y : ℝ) : |tanh x - tanh y| ≤ |x-y| := by
  obtain ⟨z,_,hz⟩ := tanh_slope x y
  rw [hz, abs_mul, abs_of_pos (sub_pos.mpr (tanh_sq_lt_one z))]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (sq_nonneg _))

theorem tanh_abs (x : ℝ) : |tanh x| ≤ |x| := by simpa using tanh_lip x 0

theorem tanh_lower {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    slopeMin M * |x-y| ≤ |tanh x - tanh y| := by
  obtain ⟨z,hz,he⟩ := tanh_slope x y
  rw [he, tanh_slope_eq, abs_mul, abs_of_pos (slopeMin_pos _)]
  have h : cosh z ≤ cosh M := cosh_le_cosh.mpr
    ((hz.trans (max_le hx hy)).trans (le_abs_self _))
  exact mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (pow_pos (cosh_pos _) 2)
      (pow_le_pow_left₀ (cosh_pos _).le h 2)) (abs_nonneg _)

theorem tanh_linear_error (x y : ℝ) :
    |tanh x - tanh y - (x-y)| ≤ (max |x| |y|)^2 * |x-y| := by
  obtain ⟨z,hz,he⟩ := tanh_slope x y
  rw [he, show (1 - tanh z ^ 2) * (x-y) - (x-y) = -(tanh z ^ 2 * (x-y)) by ring,
    abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (sq_le_sq.mpr ((tanh_abs _).trans (hz.trans (le_abs_self _))))

theorem tanh_cubic (x : ℝ) : |tanh x - x| ≤ |x|^3 := by
  simpa [max_eq_left (abs_nonneg x), pow_succ] using tanh_linear_error x 0

def atanh (u : ℝ) := log ((1+u) / (1-u)) / 2

theorem tanh_atanh {u : ℝ} (h : |u| < 1) : tanh (atanh u) = u := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  have h1 : 0 < 1+u := by linarith
  have h2 : 0 < 1-u := by linarith
  have he : exp (atanh u) ^ 2 = (1+u)/(1-u) := by
    rw [sq, ← exp_add, atanh, add_halves, exp_log (div_pos h1 h2)]
  rw [tanh_eq, exp_neg]
  have hp := exp_pos (atanh u)
  have hsum : 0 < exp (atanh u) + (exp (atanh u))⁻¹ := by positivity
  rw [div_eq_iff hsum.ne']
  field_simp
  rw [eq_div_iff h2.ne'] at he
  linarith

theorem atanh_tanh (u : ℝ) : atanh (tanh u) = u :=
  tanh_strict.injective (tanh_atanh (abs_tanh_lt_one _))

theorem cubic_deriv (c x : ℝ) :
    HasDerivAt (fun t => tanh t - t + c * t^3 / 3) (c * x^2 - tanh x ^ 2) x := by
  have h := ((tanh_deriv x).sub (hasDerivAt_id' x)).add
    ((((hasDerivAt_id' x).pow 3).const_mul c).div_const 3)
  convert h using 1
  norm_num
  ring

theorem tanh_quintic (x : ℝ) :
    |tanh x - x + x^3 / 3| ≤ 2 * |x|^5 := by
  let f := fun t : ℝ => tanh t - t + 1 * t^3 / 3
  have hf : Continuous f := continuous_iff_continuousAt.mpr
    fun t => (cubic_deriv 1 t).continuousAt
  have hpos (y : ℝ) (hy : 0 < y) : |f y| ≤ 2 * |y|^5 := by
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (fun t => 1 * t^2 - tanh t^2) hy
      hf.continuousOn (fun t _ => cubic_deriv 1 t)
    have h0 : f 0 = 0 := by simp [f]
    rw [one_mul, h0, sub_zero, sub_zero, eq_div_iff hy.ne', sq_sub_sq] at he
    have hb : |t| ≤ |y| := by rw [abs_of_pos ht.1, abs_of_pos hy]; exact ht.2.le
    rw [← he, abs_mul, abs_mul]
    have ha : |t + tanh t| ≤ 2 * |y| :=
      (abs_add_le _ _).trans (by linarith [tanh_abs t])
    have hs : |t - tanh t| ≤ |y|^3 := by
      rw [abs_sub_comm]
      exact (tanh_cubic t).trans (pow_le_pow_left₀ (abs_nonneg _) hb 3)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul ha hs (abs_nonneg _) (by positivity)) (abs_nonneg y)).trans
        (le_of_eq (by ring))
  rcases lt_trichotomy x 0 with hx | hx | hx
  · simpa only [abs_neg] using
      (show |-(tanh x - x + x^3 / 3)| ≤ 2 * |x|^5 by
        simpa only [show -(tanh x - x + x^3 / 3) = f (-x) by
          unfold f; rw [tanh_neg]; ring, abs_neg] using hpos (-x) (neg_pos.mpr hx))
  · simp [hx]
  · simpa only [f, one_mul] using hpos x hx

/-- Uniform cubic loss from the unit Lipschitz bound on a compact interval. -/
theorem tanh_coercive {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (hxy : x ≤ y) :
    tanh y - tanh x ≤ y - x - slopeMin M ^ 2 / 12 * (y - x)^3 := by
  rcases hxy.eq_or_lt with h|h
  · rw [h]; simp
  let c := slopeMin M ^ 2
  let f := fun t : ℝ => tanh t - t + c * t^3 / 3
  have hf : Continuous f := continuous_iff_continuousAt.mpr
    fun t => (cubic_deriv c t).continuousAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f (fun z => c * z^2 - tanh z^2) h
    hf.continuousOn (fun z _ => cubic_deriv c z)
  have hz' : |z| ≤ M := abs_le.mpr ⟨(abs_le.mp hx).1.trans hz.1.le,
    hz.2.le.trans (abs_le.mp hy).2⟩
  have hmin := tanh_lower hz' (show |(0:ℝ)| ≤ M by rw [abs_zero]; exact (abs_nonneg _).trans hx)
  rw [tanh_zero, sub_zero, sub_zero] at hmin
  have hsq := pow_le_pow_left₀ (mul_nonneg (slopeMin_pos M).le (abs_nonneg _)) hmin 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  have hle : f y - f x ≤ 0 := by
    rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (sub_nonneg.mpr h.le)
  unfold f c at hle
  have hr := mul_nonneg (mul_nonneg (sq_nonneg (slopeMin M)) (sub_nonneg.mpr h.le))
    (sq_nonneg (x + y))
  linarith

end Kawasaki

