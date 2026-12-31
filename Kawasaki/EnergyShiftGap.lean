import Kawasaki.EnergyShiftError

/-! Summable approximation error for the finite set of modes in the energy balance. -/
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

def shiftGap (ht : 0 ≤ T) (D M χ : ℝ) (W : Fin 3 → Paths H T) (m n : ℕ)
    (X Z Y : Trajectory T) (t : ℝ) :=
  2*χ*∑ i ∈ cut (2*m), driftError ht D M W m n X Z Y i t

theorem shiftGap_nn (ht : 0 ≤ T) (D M : ℝ) (hc : 0 ≤ χ) (W : Fin 3 → Paths H T)
    (m n : ℕ) (X Z Y : Trajectory T) (t : ℝ) :
    0 ≤ shiftGap ht D M χ W m n X Z Y t :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem EnhancedEquation.shiftGap_int (hx : EnhancedEquation ht M ν A χ p Z W X)
    (D : ℝ) (m n : ℕ) (Y : Trajectory T) :
    Integrable (shiftGap ht D M χ W m n X Z Y) (timeLaw T) :=
  (integrable_finset_sum (cut (2*m)) (fun i _ => hx.error_int D m n Y i)).const_mul _

theorem EnhancedEquation.shiftGap_limit (hx : EnhancedEquation ht M ν A χ p Z W X)
    (hw : WickTriple D φ Z W) (hc : 0 < χ) (hφ : Tendsto φ atTop atTop)
    (m : ℕ) (Y : Trajectory T) :
    Tendsto (fun n => accum (shiftGap ht D M χ W m (φ n) X Z Y) T) atTop (𝓝 0) := by
  have hh := (tendsto_finset_sum (cut (2*m)) (fun i _ =>
    hx.error_limit hw hc hφ m Y i)).const_mul (2*χ)
  simp only [Finset.sum_const_zero,mul_zero] at hh
  refine hh.congr fun n => ?_
  unfold accum shiftGap
  rw [integral_const_mul,integral_finset_sum _ (fun i _ => hx.error_int D m (φ n) Y i)]

theorem shiftWork_le (ht : 0 ≤ T) (D M A : ℝ) (hc : 0 ≤ χ) (W : Fin 3 → Paths H T)
    (m n : ℕ) (X Z : Trajectory T) (t : ℝ) :
    shiftWork ht A χ M W m X Z t ≤
      projectedWork ρ A χ D M m n (unfoldPath ht X t) (unfoldPath ht Z t) +
      shiftGap ht D M χ W m n X Z X t := by
  rw [shiftWork,projectedWork,shiftGap,← sub_le_iff_le_add',sub_sub_sub_cancel_left,
    ← mul_sub,← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  exact le_abs_self _

end Kawasaki.Energy

