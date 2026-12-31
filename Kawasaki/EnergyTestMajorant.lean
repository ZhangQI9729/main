import Kawasaki.EnergyPhaseCube

/-! An integrable square majorant with no cutoff-dependent constants. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}

def fund (ρ : Plane → ℝ) (J : ℕ) (p : Phase) := 2*gradAt ρ J p + fourthAt ρ J p

theorem fund_cont (ρ : Plane → ℝ) (J : ℕ) : Continuous (fund ρ J) :=
  (continuous_const.mul (gradAt_cont ρ J)).add (fourthAt_cont ρ J)

theorem slice_one (ρ : Plane → ℝ) (J : ℕ) (p : Phase) :
    one (slice ρ J p)^2 ≤ 2 * gradAt ρ J p :=
  one_le_grad (by unfold quadN; omega) _

theorem fund_bound (ρ : Plane → ℝ) (J : ℕ) (p : Phase) :
    let w := slice ρ J p
    one w ^ 2 + two (w*w)^2 ≤ fund ρ J p :=
  add_le_add_left (slice_one ρ J p) _

def panel (K D χ : ℝ) (J : ℕ) (z : Rough H) (p q : Phase) :=
  8*(1 + powerSize χ D J z^8 + (1+K^2)*(fund ρ J p + fund ρ J q))

theorem panel_aux {a b c d e f s U V Z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ s) (hb' : b ≤ K) (hu : c^2+e^2 ≤ U) (hv : d^2+f^2 ≤ V)
    (hz : Z = a+b*(c+d)+e+f) :
    Z^2 ≤ 8*(1+s^8+(1+K^2)*(U+V)) := by
  have hi : a^2 ≤ 1+s^8 := by
    rcases le_total s 1 with h|h
    · nlinarith [show 0 ≤ s^8 by positivity]
    exact (pow_le_pow_left₀ ha ha' 2).trans ((pow_le_pow_right₀ h
      (by decide : 2 ≤ 8)).trans (le_add_of_nonneg_left zero_le_one))
  have hj : (b*(c+d))^2 ≤ 2*K^2*(c^2+d^2) := by
    rw [mul_pow,mul_assoc]
    apply (mul_le_mul (pow_le_pow_left₀ hb hb' 2)
      (show (c+d)^2 ≤ 2*(c^2+d^2) by nlinarith [sq_nonneg (c-d)]) (sq_nonneg _)
      (sq_nonneg _)).trans_eq
    ring
  have hk : Z^2 ≤ 4*(a^2+(b*(c+d))^2+e^2+f^2) := by
    rw [hz]
    nlinarith [sq_nonneg (a-b*(c+d)),sq_nonneg (e-f),sq_nonneg (a+b*(c+d)-(e+f))]
  have hl := mul_le_mul_of_nonneg_left (add_le_add hu hv) (show 0 ≤ 1+K^2 by positivity)
  linarith [sq_nonneg c,sq_nonneg d,sq_nonneg e,sq_nonneg f,show 0 ≤ s^8 by positivity,
    mul_nonneg (sq_nonneg K) (sq_nonneg e),mul_nonneg (sq_nonneg K) (sq_nonneg f)]

end Kawasaki.Energy

