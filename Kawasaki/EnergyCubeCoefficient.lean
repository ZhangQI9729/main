import Kawasaki.EnergyConstantMode

/-! The classical cubic coefficient equals the tested Fourier coefficient of the projected cube. -/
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

def cubeMode (ρ : Plane → ℝ) (M : ℝ) (J : ℕ) (i : RealMode) (p : Phase) :=
  read (fourierT (projectedField ρ M J p ^ 3)) i

theorem cubeMode_cont (ρ : Plane → ℝ) (M : ℝ) (J : ℕ) (i : RealMode) :
    Continuous (cubeMode ρ M J i) :=
  (read_cont i).comp (continuous_pi fun k => (fourierT_cont k).comp
    ((projected_cont ρ M J).pow 3))

theorem cubeMode_eq (H : Cutoff ρ) (hJ : 0 < J) (M : ℝ) (i : RealMode) (p : Phase) :
    cubeMode ρ M J i p = cubeOn i (constant4 M + profile ρ J p) := by
  let V := projectedField ρ M J p
  have hi : Integrable (fun v => phase i.2 * ((V^3) v * conj (charT (-i.1.val) v)))
      haarTorus := (continuous_const.mul ((V^3).continuous.mul
        (Complex.continuous_conj.comp (charT _).continuous))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [cubeMode,RealMode.read,fourierT,← integral_const_mul,cubeOn_eq]
  apply Eq.trans (integral_re hi).symm
  apply integral_congr_ae
  filter_upwards [projected_ae H hJ M p] with v hv
  change (phase i.2 * ((V^3) v * conj (charT (-i.1.val) v))).re = _
  unfold V
  rw [ContinuousMap.pow_apply,← hv,charT_neg,starRingEnd_self_apply,
    mul_left_comm,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  rfl

end Kawasaki.Energy

