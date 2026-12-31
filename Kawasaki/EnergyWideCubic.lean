import Kawasaki.EnergyWideCut

/-! Exact residual identities for comparison with a stationary field. -/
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
variable {k : Frequency} {V : ℝ}

theorem block_keep (H : Cutoff ρ) (hn : 0 < n) (D M : ℝ) (hm : m ≤ 3) (p : Phase) :
    approx (wide n) (diskBlock H D M m n p) = diskBlock H D M m n p := by
  have hs : 0 < ((wide n):ℝ) := by exact_mod_cast wide_pos hn
  apply coeff_injective H roughOrder
  rw [approx,smooth_coeff H _ hs,← data,diskBlock,data,Chaos.power_coeff]
  funext k
  rw [cutSpectrum]
  by_cases he : k ∈ freqBox (2*m*n)
  · have hk := freqLen_box (mem_freqBox.mp he)
    have ha : 2*(2*m*n) ≤ wide n := by
      unfold wide
      have hh := Nat.mul_le_mul_right n (show 2*m ≤ 6 by omega)
      omega
    rw [H.one hs (hk.trans (by exact_mod_cast ha)),Complex.ofReal_one,one_mul]
  rw [Chaos.power_support ρ D m true n (spectrum M p) k he,mul_zero]

theorem block_poly_real (H : Cutoff ρ) (hn : 0 < n) (D M : ℝ) (m : ℕ) (p : Phase) :
    RealSpectrum (data (diskBlock H D M m n p)) := by
  rw [← block_wick H hn D M m,wickAt,data,wickField_coeff,lower_coeff]
  exact wick_real H (block_real H D M n p).2 _ _ _

theorem block_cube_mode (H : Cutoff ρ) (D M : ℝ) (n : ℕ) (p : Phase) (i : RealMode) :
    Comparison.mode i (diskBlock H D M 3 n p) = sharpCube ρ D M n i p := by
  rw [Comparison.mode,diskBlock,Chaos.power_coeff]
  rfl

theorem block_residual (H : Cutoff ρ) (hn : 0 < n) (hc : 0 < χ) (D M : ℝ) (p : Phase) (g : Rough H) :
    residualSq χ (wideD ρ D n) (wide n) (diskBlock H D M 1 n p) g =
    ‖approx (wide n) g - diskBlock H D M 3 n p‖^2 := by
  rw [residualSq,if_neg hc.ne',remainder,block_wick H hn]

end Kawasaki.Energy

