import Kawasaki.EnergyShiftPolynomial

/-! Every regularized mode of the shifted equation agrees with the original Wick cubic. -/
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

def shiftedAt (ρ : Plane → ℝ) (D M : ℝ) (J : ℕ) (i : RealMode) (p q : Phase) :=
  read (fourierT (shiftedPolynomial (smoothVariance ρ D J)
    (lowPass ρ J (spectrum M p)) (lowPass ρ J (spectrum 0 q)))) i

theorem shiftedAt_eq (ρ : Plane → ℝ) (D M : ℝ) (J : ℕ) (i : RealMode) (p q : Phase) :
    shiftedAt ρ D M J i p q = cubicAt ρ D M J i (p+q) := by
  rw [shiftedAt,shiftedPolynomial_eq,cubicAt,wickApprox,cutoffWick,
    spectrum_split,lowPass_split]

def ShiftLimit (ht : 0 ≤ T) (ρ : Plane → ℝ) (D M : ℝ) (φ : ℕ → ℕ)
    (Y Z : Trajectory T) (F : RealMode → Lp ℝ 1 (timeLaw T)) :=
  ∀ i, Tendsto (fun n => ∫ t, |shiftedAt ρ D M (φ n) i
    (unfoldPath ht Y t) (unfoldPath ht Z t) - F i t| ∂timeLaw T) atTop (𝓝 0)

theorem shiftLimit_iff {F : RealMode → Lp ℝ 1 (timeLaw T)} :
    ShiftLimit ht ρ D M φ Y Z F ↔
    ∀ i, Tendsto (fun n => packedCube ht ρ D M (φ n) i (Y+Z)) atTop (𝓝 (F i)) := by
  have hd (i : RealMode) (n : ℕ) : dist (packedCube ht ρ D M (φ n) i (Y+Z)) (F i) =
      ∫ t, |shiftedAt ρ D M (φ n) i (unfoldPath ht Y t) (unfoldPath ht Z t) -
        F i t| ∂timeLaw T := by
    rw [l1_distance,packedCube]
    apply integral_congr_ae
    filter_upwards [(time_int (cubicPath_cont ht ρ D M (φ n) i (Y+Z)) T).coeFn_toL1]
      with t h
    rw [h,shiftedAt_eq]; rfl
  apply forall_congr'
  intro i
  conv_rhs => rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [hd]

end Kawasaki.Energy

