import Kawasaki.EnergyEnhancedBound

/-! Reserve seven quarters of the viscosity in the linear difference estimate. -/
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
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}

theorem strong_mode (hn : 0 < ν) (ha : 0 ≤ t) (ht : t ≤ 1) (hi : 0 < s) (A b : ℝ) :
    2*(t*(√s*b)/s*(-ν*s^2*(√s*b) + A*s*(√s*b))) + (7*ν/4)*(s*(t*(√s*b))^2)
      ≤ 4/ν*A^2 * (t*b^2) := by
  have hb : 0 ≤ t*b^2*((2*A-ν*s/2)^2 + (1-t)*(7/4)*(ν*s)^2) :=
    mul_nonneg (by positivity) (add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (by norm_num)) (sq_nonneg _)))
  rw [← sub_nonneg]
  have he :
      4/ν*A^2 * (t*b^2) -
        (2*(t*(√s*b)/s*(-ν*s^2*(√s*b)+A*s*(√s*b))) + (7*ν/4)*(s*(t*(√s*b))^2)) =
      t*b^2*((2*A-ν*s/2)^2+(1-t)*(7/4)*(ν*s)^2)/ν := by
    field_simp
    ring_nf
    rw [sq_sqrt hi.le]
    ring
  rw [he]
  exact div_nonneg hb hn.le

theorem strong_linear (H : Cutoff ρ) (hn : 0 < ν) (m : ℕ) (A : ℝ) (p : Phase) :
    linearWork ρ ν A m p + (7*ν/4)*gradAt ρ m p ≤ 4/ν*A^2 * ‖p‖^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (light_le H m p) (by positivity))
  rw [linearWork,gradAt,grad,light,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [component,row,spectrum_read]
  exact strong_mode hn (H.nonneg _) (H.cut_le_one _ _) (rate_pos i) A (p i)

end Kawasaki.Energy

