import Kawasaki.EnergySharpLinear

/-! Difference estimate on the fine grid using the bounds on the first two Wick powers. -/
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

theorem Dual.noise_cross (hd : Dual ρ C) (H : Cutoff ρ) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hm : 0 < m) (h : 2*m ≤ n) (hz : NoiseBound ρ D M U n r) (hg : gamma ρ n p q ≤ B) :
    crossWork ρ D M χ m n (p+r) (q+r) ≤
      ν/16*(12*gradAt ρ n (p-q) + 3*penalty (threshold C ν χ) U U B*‖p-q‖^2) +
      2*χ*mixedGap ρ m n p q := by
  have h' : m ≤ n := by omega
  have hn' : 0 < n := by omega
  have hs (u : Phase) : gridAt ρ M n (u+r) - gridAt ρ M n r = slice ρ n u := by
    rw [gridAt_diff H hn',add_sub_cancel_right]
  have hv : slice ρ n p + slice ρ n q =
      (gridAt ρ M n (p+r) - gridAt ρ M n r) +
        (gridAt ρ M n (q+r) - gridAt ρ M n r) := by rw [hs,hs]
  have hw : slice ρ n (p-q) = gridAt ρ M n (p+r) - gridAt ρ M n (q+r) := by
    rw [gridAt_diff H hn',add_sub_add_right_eq_sub]
  obtain ⟨hi,hi',he⟩ := interpolate H hm h' (p-q)
  rw [crossWork_eq H h',add_sub_add_right_eq_sub]
  apply (hd.mixed_work hn hc (by unfold quadN; omega) hw hv hz.1 hz.2.1
    ((slice_gamma _ _ _ _).trans hg) (sq_nonneg ‖p-q‖) hi hi' he).trans
  refine add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (three_grad H hm h (p-q)) le_rfl) (by positivity)) (le_of_eq ?_)
  rw [hs,hs,mixedGap,← offsetWave_sq H hm h',fourthAt,fourthAt,
    sqrt_sq (two_nonneg _),sqrt_sq (two_nonneg _)]
  rfl

def noiseRate (C ν A χ U B : ℝ) :=
  4/ν*A^2 + 3*ν/16*penalty (threshold C ν χ) U U B

theorem Dual.work_difference (hd : Dual ρ C) (H : Cutoff ρ) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hm : 0 < m) (h : 2*m ≤ n) (hz : NoiseBound ρ D M U n r)
    (hg : gamma ρ n p q ≤ B) (A : ℝ) :
    linearWork ρ ν A m (p-q) + crossWork ρ D M χ m n (p+r) (q+r) +
      ν*gradAt ρ m (p-q) ≤ noiseRate C ν A χ U B*‖p-q‖^2 +
      ν*(gradAt ρ n (p-q)-gradAt ρ m (p-q)) + 2*χ*mixedGap ρ m n p q := by
  have ha := hd.noise_cross H hn hc hm h hz hg
  have hb := strong_linear H hn m A (p-q)
  unfold noiseRate
  linarith only [ha,hb,mul_le_mul_of_nonneg_left (grad_nested H hm h (p-q)) hn.le]

end Kawasaki.Energy

