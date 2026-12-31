import Kawasaki.EnergyTwinBalance

/-! Error made in replacing both cubic drift terms by grid values. -/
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

def twinGap (ht : 0 ≤ T) (D M χ : ℝ) (W : Fin 3 → Paths H T)
    (m n : ℕ) (X Y Z : Trajectory T) (t : ℝ) :=
  shiftGap ht D M χ W m n X Z (X-Y) t + shiftGap ht D M χ W m n Y Z (X-Y) t

theorem twinGap_nn (ht : 0 ≤ T) (D M : ℝ) (hc : 0 ≤ χ) (W : Fin 3 → Paths H T)
    (m n : ℕ) (X Y Z : Trajectory T) (t : ℝ) :
    0 ≤ twinGap ht D M χ W m n X Y Z t :=
  add_nonneg (shiftGap_nn _ _ _ hc _ _ _ _ _ _ _) (shiftGap_nn _ _ _ hc _ _ _ _ _ _ _)

theorem EnhancedEquation.twinGap_int (hx : EnhancedEquation ht M ν A χ p Z W X)
    (hy : EnhancedEquation ht M ν A χ q Z W Y) (D : ℝ) (m n : ℕ) :
    Integrable (twinGap ht D M χ W m n X Y Z) (timeLaw T) :=
  (hx.shiftGap_int D m n (X-Y)).add (hy.shiftGap_int D m n (X-Y))

theorem EnhancedEquation.twinGap_limit (hx : EnhancedEquation ht M ν A χ p Z W X)
    (hy : EnhancedEquation ht M ν A χ q Z W Y) (hw : WickTriple D φ Z W)
    (hc : 0 < χ) (hφ : Tendsto φ atTop atTop) (m : ℕ) :
    Tendsto (fun j => accum (twinGap ht D M χ W m (φ j) X Y Z) T) atTop (𝓝 0) := by
  have h := (hx.shiftGap_limit hw hc hφ m (X-Y)).add (hy.shiftGap_limit hw hc hφ m (X-Y))
  rw [add_zero] at h
  exact h.congr fun j => (integral_add (hx.shiftGap_int D m (φ j) (X-Y))
    (hy.shiftGap_int D m (φ j) (X-Y))).symm

theorem twinWork_le (ht : 0 ≤ T) (D M : ℝ) (hc : 0 ≤ χ) (W : Fin 3 → Paths H T)
    (m n : ℕ) (X Y Z : Trajectory T) (t : ℝ) :
    twinWork ht M χ W m X Y t ≤
      crossWork ρ D M χ m n (unfoldPath ht X t + unfoldPath ht Z t)
        (unfoldPath ht Y t + unfoldPath ht Z t) + twinGap ht D M χ W m n X Y Z t := by
  rw [twinWork,crossWork,twinGap,shiftGap,shiftGap,unfold_sub,add_sub_add_right_eq_sub]
  simp only [neg_mul]
  rw [← sub_le_iff_le_add',neg_sub_neg,← mul_sub,← mul_add,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub,sub_sub_sub_comm,mul_sub,sub_eq_add_neg]
  simp only [driftError,unfold_sub,cubicPath]
  exact add_le_add (le_abs_self _) (neg_le_abs _)

end Kawasaki.Energy

