import Kawasaki.EnergyModeRemainder

/-! Time cost of replacing the renormalized cube in the low-mode balance. -/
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

def workGap (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M χ : ℝ) (φ : ℕ → ℕ)
    (m n : ℕ) (X Y : Trajectory T) (t : ℝ) :=
  2*χ*∑ i ∈ cut (2*m), (oneGap ht ρ D M χ φ m n X (X-Y) i t +
    oneGap ht ρ D M χ φ m n Y (X-Y) i t)

theorem workGap_nn (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M : ℝ) (hc : 0 ≤ χ) (φ : ℕ → ℕ)
    (m n : ℕ) (X Y : Trajectory T) (t : ℝ) :
    0 ≤ workGap ht ρ D M χ φ m n X Y t :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => add_nonneg
    (abs_nonneg _) (abs_nonneg _))

theorem workGap_int (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M χ : ℝ) (φ : ℕ → ℕ)
    (m n : ℕ) (X Y : Trajectory T) :
    Integrable (workGap ht ρ D M χ φ m n X Y) (timeLaw T) :=
  (integrable_finset_sum (cut (2*m)) (fun i _ =>
    (oneGap_int ht ρ D M χ φ m n X (X-Y) i).add
      (oneGap_int ht ρ D M χ φ m n Y (X-Y) i))).const_mul _

theorem Solves.workGap_limit (hx : Solves ht ρ M D ν A χ φ p w X)
    (hy : Solves ht ρ M D ν A χ φ q w Y) (hc : 0 ≤ χ) (m : ℕ) :
    Tendsto (fun n => accum (workGap ht ρ D M χ φ m (φ n) X Y) T) atTop (𝓝 0) := by
  rcases hc.eq_or_lt with hχ|hχ
  · simp [accum,workGap,← hχ]
  have hh (i : RealMode) := (hx.oneGap_limit hχ m (X-Y) i).add (hy.oneGap_limit hχ m (X-Y) i)
  have hu := (tendsto_finset_sum (cut (2*m)) (fun i _ => hh i)).const_mul (2*χ)
  simp only [add_zero,Finset.sum_const_zero,mul_zero] at hu
  refine hu.congr (fun n => ?_)
  unfold accum workGap
  rw [integral_const_mul,integral_finset_sum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (integral_add (oneGap_int _ _ _ _ _ _ _ _ _ _ _) (oneGap_int _ _ _ _ _ _ _ _ _ _ _)).symm
  exact fun i _ => (oneGap_int _ _ _ _ _ _ _ _ _ _ _).add (oneGap_int _ _ _ _ _ _ _ _ _ _ _)

theorem replace_work (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M : ℝ) (hc : 0 ≤ χ) (φ : ℕ → ℕ)
    (m n : ℕ) (X Y : Trajectory T) (t : ℝ) :
    cubeWork ht ρ D M χ φ m X Y t ≤
      crossWork ρ D M χ m n (unfoldPath ht X t) (unfoldPath ht Y t) +
        workGap ht ρ D M χ φ m n X Y t := by
  rw [cubeWork,crossWork,workGap,unfold_sub]
  simp only [neg_mul]
  rw [← sub_le_iff_le_add',neg_sub_neg,← mul_sub,← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [oneGap,unfold_sub,cubeDiff,cubicPath]
  rw [← mul_sub,sub_sub_sub_comm,mul_sub]
  rw [sub_eq_add_neg]
  exact add_le_add (le_abs_self _) (neg_le_abs _)

end Kawasaki.Energy

