import Kawasaki.EnergyCubeCoefficient

/-! Growth of the weak ordinary cubic controlled by the quartic energy. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {a d : ℝ} {φ₁ : ℕ → ℕ}

def cubeWeight (i : RealMode) := ‖pair2‖ * ‖times4‖ ^ 2 * ‖wave4 i‖

theorem cubeWeight_nn (i : RealMode) : 0 ≤ cubeWeight i := by unfold cubeWeight; positivity

theorem cubeOn_bound (i : RealMode) (f : Space4) :
    |cubeOn i f| ≤ cubeWeight i * ‖f‖^3 := by
  rw [← Real.norm_eq_abs,cubeOn]
  apply (pair2.le_opNorm₂ _ _).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (times4.le_opNorm₂ f f) (norm_nonneg pair2))
    (times4.le_opNorm₂ f (wave4 i)) (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by unfold cubeWeight; ring)

theorem cube_majorant (x y : ℝ) : (x+y)^3 ≤ 1 + 8*(x^4+y^4) := by
  have ha : (x+y)^3 ≤ 1 + (x+y)^4 := by
    rcases le_total (x+y) 1 with h|h
    · exact (show (x+y)^3 ≤ (1:ℝ)^3 from (Odd.strictMono_pow (by decide : Odd 3)).monotone h).trans
        (by nlinarith [sq_nonneg ((x+y)^2)])
    exact le_trans (pow_le_pow_right₀ h (by decide : 3 ≤ 4)) (by linarith)
  have hb : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
  nlinarith [pow_le_pow_left₀ (sq_nonneg (x+y)) hb 2,sq_nonneg (x^2-y^2)]

theorem H1.ordinary_bound (hp : H1 p) (H : Cutoff ρ) (hJ : 0 < J) (M : ℝ) (i : RealMode) :
    |cubeMode ρ M J i p| ≤ cubeWeight i *
      (1 + 8*(‖constant4 M‖^4 + H.smoothC^4*‖function4 ρ p‖^4)) := by
  rw [cubeMode_eq H hJ]
  apply (cubeOn_bound _ _).trans
  apply mul_le_mul_of_nonneg_left _ (cubeWeight_nn _)
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 3).trans
  apply (cube_majorant _ _).trans
  rw [profile_norm H hJ]
  linarith [hp.fourth_le H hJ]

end Kawasaki.Energy

