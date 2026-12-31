import Kawasaki.EnergyShiftedStarts
import Kawasaki.SobolevOrder

/-! Uniform first-order Sobolev bounds for low frequencies including the constant mode. -/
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

def hSize (M : ℝ) (p : Phase) := √(2 * (M^2 + 2 * gradFull p))

theorem hSize_nonneg (M : ℝ) (p : Phase) : 0 ≤ hSize M p := sqrt_nonneg _

theorem hSize_sq (M : ℝ) (p : Phase) :
    hSize M p ^ 2 = 2 * (M^2 + 2 * gradFull p) := by
  have h : 0 ≤ gradFull p := tsum_nonneg fun i => modeCost_nn p i
  rw [hSize,sq_sqrt (by positivity)]

theorem one_constant (M : ℝ) (N : ℕ) : one (fun _ : Grid N => M)^2 = M^2 := by
  have he := Auxiliary.sob_scale 1 M (1 : Grid N → ℝ)
  have ho : gridHSq 1 (cx (1 : Grid N → ℝ)) = 1 := by
    rw [← first_sq,show cx (1 : Grid N → ℝ) = 1 from by ext1; simp [cx],first_one,one_pow]
  rw [ho,mul_one] at he
  simpa only [one,first_sq,Pi.one_apply,mul_one] using he

theorem nodes_mass (H : Cutoff ρ) (hm : 0 < m) (N : ℕ) (M : ℝ) (p : Phase) :
    nodes ρ m N (spectrum M p) =
    (fun _ => M) + waves (2*m) N (row ρ m (spectrum 0 p)) := by
  have he : row ρ m (spectrum M p) = row ρ m (spectrum 0 p) := by
    funext i
    rw [row,row,spectrum_read,spectrum_read]
  funext j
  rw [nodes_waves H hm (spectrum_real _ _) (spectrum_mean _ _),he]
  rfl

theorem H1.nodes_one (hp : H1 p) (H : Cutoff ρ) (hm : 0 < m) (hN : 2*m ≤ N) (M : ℝ) :
    one (nodes ρ m N (spectrum M p)) ≤ hSize M p := by
  rw [nodes_mass H hm]
  apply le_of_sq_le_sq _ (hSize_nonneg _ _)
  rw [hSize_sq]
  have hu (f g : Grid N → ℝ) : one (f+g)^2 ≤ 2*(one f^2 + one g^2) := by
    simp only [one,first_sq]
    exact Auxiliary.sob_add _ _ _
  apply (hu _ _).trans
  rw [one_constant]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ((one_le_grad hN _).trans
    (mul_le_mul_of_nonneg_left (hp.grad_le H m) (by norm_num)))) (by norm_num)

end Kawasaki.Energy

