import Kawasaki.EnergyCrossWork

/-! Dissipation with the low multiplier in the H⁻¹ energy. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}

def linearWork (ρ : Plane → ℝ) (ν A : ℝ) (m : ℕ) (p : Phase) :=
  2*∑ i ∈ cut (2*m), component ρ m p i / rate i * linearPart ν A i p

theorem linear_mode (hn : 0 < ν) (ha : 0 ≤ t) (ht : t ≤ 1) (hi : 0 < s) (A b : ℝ) :
    2*(t*(√s*b)/s*(-ν*s^2*(√s*b) + A*s*(√s*b))) + ν*(s*(t*(√s*b))^2)
      ≤ 1/ν*A^2 * (t*b^2) := by
  have hb : 0 ≤ t*b^2*((A-ν*s)^2 + (1-t)*(ν*s)^2) :=
    mul_nonneg (by positivity) (add_nonneg (sq_nonneg _)
      (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _)))
  rw [← sub_nonneg]
  have he :
      1/ν*A^2 * (t*b^2) -
        (2*(t*(√s*b)/s*(-ν*s^2*(√s*b)+A*s*(√s*b))) + ν*(s*(t*(√s*b))^2)) =
      t*b^2*((A-ν*s)^2+(1-t)*(ν*s)^2)/ν := by
    field_simp
    ring_nf
    rw [sq_sqrt hi.le]
    ring
  rw [he]
  exact div_nonneg hb hn.le

theorem linearWork_le (H : Cutoff ρ) (hn : 0 < ν) (m : ℕ) (A : ℝ) (p : Phase) :
    linearWork ρ ν A m p ≤ 1/ν*A^2 * ‖p‖^2 - ν*gradAt ρ m p := by
  rw [le_sub_iff_add_le]
  apply le_trans _ (mul_le_mul_of_nonneg_left (light_le H m p) (by positivity))
  rw [linearWork,gradAt,grad,light,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [component,row,spectrum_read]
  exact linear_mode hn (H.nonneg _) (H.cut_le_one _ _) (rate_pos i) A (p i)

theorem light_nn (H : Cutoff ρ) (J : ℕ) (p : Phase) : 0 ≤ light ρ J p :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (H.nonneg _) (sq_nonneg _)

theorem mix_nn (ρ : Plane → ℝ) (m n : ℕ) (p q : Phase) : 0 ≤ mixedGap ρ m n p q := by
  unfold mixedGap; positivity

end Kawasaki.Energy

