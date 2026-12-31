import Kawasaki.Temperature

/-! Convergence of the scalar coefficients in the two regimes in §6. -/
open Filter Real
open scoped Topology
noncomputable section
namespace Kawasaki

variable {ε β q C : ℕ → ℝ} {A a d g b Q L χ : ℝ}

theorem small_log_power (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ n, 0 < ε n)
    (hC : ∀ᶠ n in atTop, |C n| ≤ L * (1 + |log (ε n)|)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => ε n ^ r * C n) atTop (𝓝 0) := by
  have he' : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨he, Eventually.of_forall hp⟩
  have h₁ := he.rpow_const (Or.inr hr.le)
  rw [Real.zero_rpow hr.ne'] at h₁
  have h₂ := ((tendsto_log_mul_rpow_nhdsGT_zero hr).comp he').abs
  rw [abs_zero] at h₂
  have h := (h₁.add h₂).const_mul L
  rw [zero_add, mul_zero] at h
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h
  filter_upwards [hC] with n hn
  simp only [Function.comp_apply, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hp n) r)]
  exact (mul_le_mul_of_nonneg_left hn (Real.rpow_pos_of_pos (hp n) r).le).trans
    (le_of_eq (by ring))

theorem small_contact (he : Tendsto ε atTop (𝓝 0))
    (hq : ∀ᶠ n in atTop, |q n| ≤ Q * ε n) : Tendsto q atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hq
    (by simpa using he.const_mul Q)

theorem critical_parameters (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ n, 0 < ε n)
    (hC : ∀ᶠ n in atTop, |C n| ≤ L * (1 + |log (ε n)|))
    (hβ : ∀ᶠ n in atTop, β n =
      criticalBeta (ε n) (accel a (1/2) (ε n)) (amplitude d (1/2) (ε n)) (C n) A) :
    Tendsto β atTop (𝓝 1) ∧ Tendsto (fun n => C n * (β n-1)) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n => ε n * C n) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using small_log_power he hp hC (by norm_num : (0:ℝ) < 1)
  have h₂ : Tendsto (fun n => ε n * C n^2) atTop (𝓝 0) := by
    have h := (small_log_power he hp hC (by norm_num : (0:ℝ) < 1/2)).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    rw [mul_pow, ← Real.rpow_mul_natCast (hp n).le,
      show (1/2:ℝ) * (↑(2:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  constructor
  · have ht := ((h₁.const_mul (d^2)).add (he.const_mul (2*A*a))).const_add 1
    simp only [mul_zero, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hβ] with n h
    rw [h, critical_beta_power (hp n)]
    ring
  · have ht := (h₂.const_mul (d^2)).add (h₁.const_mul (2*A*a))
    simp only [mul_zero, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hβ] with n h
    rw [h, critical_beta_power (hp n)]
    ring

theorem contact_tendsto (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ n, 0 < ε n)
    (hC : ∀ᶠ n in atTop, |C n| ≤ L * (1 + |log (ε n)|))
    (hβ : ∀ᶠ n in atTop, β n =
      criticalBeta (ε n) (accel a (1/2) (ε n)) (amplitude d (1/2) (ε n)) (C n) A)
    (hq : ∀ᶠ n in atTop, |q n| ≤ Q * ε n) (χ : ℝ) :
    Tendsto (fun n => contactCoeff A χ (C n) (β n) (q n)) atTop (𝓝 0) := by
  obtain ⟨hb,hbc⟩ := critical_parameters he hp hC hβ
  have hq0 := small_contact he hq
  have hqc : Tendsto (fun n => C n * q n) atTop (𝓝 0) := by
    have hl : Tendsto (fun n => ε n * C n) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using small_log_power he hp hC (by norm_num : (0:ℝ) < 1)
    have ht := hl.abs.const_mul Q
    rw [abs_zero, mul_zero] at ht
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
    filter_upwards [hq] with n hn
    simp only [Function.comp_apply, abs_mul, abs_of_pos (hp _)]
    exact (mul_le_mul_of_nonneg_left hn (abs_nonneg _)).trans (le_of_eq (by ring))
  have ht := ((hb.mul hq0).const_mul A).add (((hbc.mul
    (((hb.pow 2).add hb).add_const 1)).add (hb.mul hqc)).const_mul (3*χ))
  simp only [mul_zero, zero_mul, zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  unfold contactCoeff
  ring

theorem stable_parameters (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ n, 0 < ε n)
    (ha : 0 < a) (hb : b < 1)
    (ht : Tendsto (fun n => tempScale (ε n) (accel a b (ε n)) (β n)) atTop (𝓝 A)) :
    Tendsto β atTop (𝓝 1) := by
  have hs := he.rpow_const (Or.inr (show 0 ≤ 2-2*b by linarith))
  rw [Real.zero_rpow (by linarith : 2 - 2*b ≠ 0)] at hs
  have hh := ((hs.const_mul (2*a)).mul ht).const_add 1
  simp only [mul_zero, zero_mul, add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  rw [mul_assoc (2:ℝ) a, ← accel_over_mesh (hp n) a b]
  unfold tempScale
  have hx := hp n
  have hα : 0 < accel a b (ε n) := by unfold accel; positivity
  field_simp
  ring

theorem stable_cubic (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ n, 0 < ε n)
    {ζ : ℝ} (hz : ζ < 4*b-2) (a d : ℝ) :
    Tendsto (fun n => cubicScale (ε n) (accel a b (ε n)) (amplitude d b (ε n)) *
      ε n ^ (-ζ)) atTop (𝓝 0) := by
  have ht := (he.rpow_const (Or.inr (sub_pos.mpr hz).le)).const_mul (d^2/(6*a))
  rw [Real.zero_rpow (sub_pos.mpr hz).ne', mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [cubic_power (hp n), mul_assoc, ← Real.rpow_add (hp n), sub_eq_add_neg _ ζ]

end Kawasaki

