import Kawasaki.DriftModes

/-! §6, p:renormalized-drift. Real coefficients of a fixed Fourier mode.
Only the second-order low-mode expansion of the Kac multiplier is needed. -/
open Filter Real
open scoped Topology
noncomputable section
namespace Kawasaki

variable {ε β q C lam w : ℕ → ℝ} {a d b ν A ω L Q : ℝ}

theorem symbol_tendsto (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ n, 0 < ε n)
    (ha : 0 < a) (hb : b < 1)
    (hgap : Tendsto (fun n => spectralGap (ε n) (accel a b (ε n)) (lam n)) atTop (𝓝 A)) :
    Tendsto lam atTop (𝓝 1) := by
  have hs := he.rpow_const (Or.inr (show 0 ≤ 2-2*b by linarith))
  rw [Real.zero_rpow (by linarith : 2 - 2*b ≠ 0)] at hs
  have ht := ((hs.const_mul (2*a)).mul hgap).const_sub 1
  simp only [mul_zero, zero_mul, sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [mul_assoc (2:ℝ) a, ← accel_over_mesh (hp n)]
  have hx := hp n
  have hα : 0 < accel a b (ε n) := by unfold accel; positivity
  unfold spectralGap
  field_simp
  ring

theorem critical_linear_identity {ε α : ℝ} (hε : ε ≠ 0) (hα : α ≠ 0)
    (δ β q C lam w A : ℝ) (hβ : β = criticalBeta ε α δ C A) :
    driftLinear ε α β q lam (cubicScale ε α δ) C w =
    -w * ((1-β*q) * spectralGap ε α lam - A*lam +
      contactCoeff A (cubicScale ε α δ) C β q * lam) := by
  unfold driftLinear
  have ht : tempScale ε α β = A + 3 * cubicScale ε α δ * C := by
    rw [hβ, critical_identity hε hα]
  rw [ht, contactCoeff]
  ring

theorem critical_modes (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ n, 0 < ε n) (ha : 0 < a)
    (hC : ∀ᶠ n in atTop, |C n| ≤ L * (1 + |log (ε n)|))
    (hβ : ∀ᶠ n in atTop, β n =
      criticalBeta (ε n) (accel a (1/2) (ε n)) (amplitude d (1/2) (ε n)) (C n) A)
    (hq : ∀ᶠ n in atTop, |q n| ≤ Q * ε n)
    (hw : Tendsto w atTop (𝓝 ω))
    (hgap : Tendsto (fun n => spectralGap (ε n) (accel a (1/2) (ε n)) (lam n))
      atTop (𝓝 (ν * ω))) :
    Tendsto (fun n => driftLinear (ε n) (accel a (1/2) (ε n)) (β n) (q n) (lam n)
      (cubicScale (ε n) (accel a (1/2) (ε n)) (amplitude d (1/2) (ε n))) (C n) (w n))
        atTop (𝓝 (-ν*ω^2+A*ω)) ∧
    Tendsto (fun n => driftCubic (β n) (lam n)
      (cubicScale (ε n) (accel a (1/2) (ε n)) (amplitude d (1/2) (ε n))) (w n))
        atTop (𝓝 (-(d^2/(6*a))*ω)) := by
  have hl := symbol_tendsto he hp ha (by norm_num) hgap
  have hb := (critical_parameters he hp hC hβ).1
  have hq0 := small_contact he hq
  have hr := contact_tendsto he hp hC hβ hq (d^2/(6*a))
  constructor
  · have ht := hw.neg.mul (((((hb.mul hq0).const_sub 1).mul hgap).sub
      (hl.const_mul A)).add (hr.mul hl))
    rw [show -ω * ((1 - 1*0) * (ν*ω) - A*1 + 0*1) = -ν*ω^2+A*ω by ring] at ht
    refine ht.congr' ?_
    filter_upwards [hβ] with n hn
    have he₀ := hp n
    have hα : 0 < accel a (1/2) (ε n) := by unfold accel; positivity
    rw [critical_linear_identity he₀.ne' hα.ne' _ _ _ _ _ _ _ hn, cubic_critical he₀]
  · have ht := (((hw.neg.mul (hb.pow 3)).mul_const (d^2/(6*a))).mul hl)
    rw [show -ω*1^3*(d^2/(6*a))*1 = -(d^2/(6*a))*ω by ring] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [driftCubic]
    rw [cubic_critical (hp n)]

theorem stable_modes (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ n, 0 < ε n)
    (ha : 0 < a) (hb : b < 1)
    (ht : Tendsto (fun n => tempScale (ε n) (accel a b (ε n)) (β n)) atTop (𝓝 A))
    (hq : ∀ᶠ n in atTop, |q n| ≤ Q * ε n)
    (hw : Tendsto w atTop (𝓝 ω))
    (hgap : Tendsto (fun n => spectralGap (ε n) (accel a b (ε n)) (lam n))
      atTop (𝓝 (ν * ω))) {ζ : ℝ} (hz : ζ < 4*b-2) (d : ℝ) :
    Tendsto (fun n => driftLinear (ε n) (accel a b (ε n)) (β n) (q n) (lam n)
      (cubicScale (ε n) (accel a b (ε n)) (amplitude d b (ε n))) 0 (w n))
        atTop (𝓝 (-ν*ω^2+A*ω)) ∧
    Tendsto (fun n => driftCubic (β n) (lam n)
      (cubicScale (ε n) (accel a b (ε n)) (amplitude d b (ε n))) (w n) * ε n ^ (-ζ))
        atTop (𝓝 0) := by
  have hl := symbol_tendsto he hp ha hb hgap
  have hβ := stable_parameters he hp ha hb ht
  have hq0 := small_contact he hq
  constructor
  · have h := hw.neg.mul (((hβ.mul hq0).const_sub 1).mul (hgap.sub (ht.mul hl)))
    rw [show -ω * ((1 - 1*0) * (ν*ω - A*1)) = -ν*ω^2+A*ω by ring] at h
    simpa only [driftLinear, mul_zero, zero_mul, add_zero] using h
  · have h := ((hw.neg.mul (hβ.pow 3)).mul hl).mul (stable_cubic he hp hz a d)
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [driftCubic]
    ring

end Kawasaki

