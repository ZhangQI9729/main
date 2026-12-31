import Kawasaki.EnergyWickModes

/-! All four terms in the shifted equation, with their correct binomial coefficients. -/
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
variable {W : Fin 3 → Paths H T} {j : Fin 3}

theorem realFourier_add (i : RealMode) (F G : C(Torus,ℂ)) :
    read (fourierT (F+G)) i = read (fourierT F) i + read (fourierT G) i := by
  rw [Comparison.fourier_add,RealMode.read,Pi.add_apply,mul_add,Complex.add_re]; rfl

theorem polynomial_read (i : RealMode) (C : ℝ) (v z : C(Torus,ℂ)) :
    read (fourierT (shiftedPolynomial C v z)) i =
      read (fourierT (v^3)) i + 3*read (fourierT (v*v*z)) i +
      3*read (fourierT (v*hermiteT 2 z C)) i + read (fourierT (hermiteT 3 z C)) i := by
  have he : shiftedPolynomial C v z = v^3 +
      (v*v*z + (v*v*z + v*v*z)) +
      (v*hermiteT 2 z C + (v*hermiteT 2 z C + v*hermiteT 2 z C)) +
      hermiteT 3 z C := by unfold shiftedPolynomial; ring
  simp only [he,realFourier_add]
  ring

def shiftedDrift (ht : 0 ≤ T) (M : ℝ) (W : Fin 3 → Paths H T) (i : RealMode)
    (X : Trajectory T) (s : ℝ) :=
  ordinaryPath ht ρ M i X s + 3*mixedPath ht M M i X X (W 0) s +
  3*mixedPath ht M 1 i X 0 (W 1) s + roughMode ht i (W 2) s

theorem cubicPath_four (ht : 0 ≤ T) (H : Cutoff ρ) (D M : ℝ) (φ : ℕ → ℕ)
    (i : RealMode) (X Z : Trajectory T) (hn : 0 < φ n) (s : ℝ) :
    cubicPath ht ρ D M (φ n) i (X+Z) s =
      ordinarySequence ht ρ M i X φ n s +
      3*mixedSequence ht M M i X X φ (smoothPowers H D φ Z 0) n s +
      3*mixedSequence ht M 1 i X 0 φ (smoothPowers H D φ Z 1) n s +
      roughMode ht i (smoothPowers H D φ Z 2 n) s := by
  have ha : unfoldPath ht (X+Z) s = unfoldPath ht X s + unfoldPath ht Z s := rfl
  rw [cubicPath,ha,← shiftedAt_eq,shiftedAt,polynomial_read,ordinarySequence,cubeMode]
  simp only [mixedSequence,roughMode,Comparison.mode,Comparison.extend,← show
    ∀ x : Rough H, data x = coeff H roughOrder x from fun _ => rfl,smoothPowers_data]
  simp only [wickApprox,mixedAt_test,show unfoldPath ht (0 : Trajectory T) s = 0 from rfl,
    projected_one H hn,mul_one]
  rfl

end Kawasaki.Energy

