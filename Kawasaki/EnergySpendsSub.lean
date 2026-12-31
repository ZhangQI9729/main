import Kawasaki.EnergyDifference

/-! Difference estimates relative to a common reference trajectory. -/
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

theorem fee_sub (hn : 0 < ν) (hc : 0 ≤ χ) (ρ : Plane → ℝ) (J : ℕ) (p q : Phase) :
    fee ρ ν χ J (p-q) ≤ 8 * (fee ρ ν χ J p + fee ρ ν χ J q) := by
  have hg := mul_le_mul_of_nonneg_left (gradAt_sub ρ J p q) hn.le
  have hf := mul_le_mul_of_nonneg_left (fourthAt_sub ρ J p q) (show 0 ≤ χ/2 by positivity)
  have hh (x) : 0 ≤ ν*gradAt ρ J x := mul_nonneg hn.le (grad_nn _ _)
  unfold fee
  linarith [hh p,hh q]

theorem unfold_sub (ht : 0 ≤ T) (X Y : Trajectory T) (s : ℝ) :
    unfoldPath ht (X-Y) s = unfoldPath ht X s - unfoldPath ht Y s := rfl

theorem Spends.sub (hx : Spends ht ρ ν χ X B) (hy : Spends ht ρ ν χ Y C)
    (hn : 0 < ν) (hc : 0 ≤ χ) : Spends ht ρ ν χ (X-Y) (8*(B+C)) := by
  intro J hJ
  have hi (U : Trajectory T) := time_int ((fee_cont ρ ν χ J).comp (unfold_cont ht U)) T
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (hx J hJ) (hy J hJ)) (by norm_num))
  unfold outlay accum
  erw [← integral_add (hi X) (hi Y),← integral_const_mul]
  exact integral_mono (hi (X-Y)) (((hi X).add (hi Y)).const_mul _)
    (fun _ => fee_sub hn hc ρ J _ _)

theorem Spends.diff (hx : Spends ht ρ ν χ (X-Z) B) (hy : Spends ht ρ ν χ (Y-Z) C)
    (hn : 0 < ν) (hc : 0 ≤ χ) : Spends ht ρ ν χ (X-Y) (8*(B+C)) := by
  simpa only [sub_sub_sub_cancel_right] using hx.sub hy hn hc

end Kawasaki.Energy

