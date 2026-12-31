import Kawasaki.EnergyProjectedWork

/-! Coercive estimate with only a high-mode gradient error and an L⁴ approximation error. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {U : ℝ}

def loadRate (C ν A χ U : ℝ) := 1/ν*A^2 + ν/16*noiseScale C ν χ U^16
def loadConst (C ν A χ U : ℝ) := linearBudget C ν A U + linearBudget C ν (-χ) U

theorem loadRate_nn (hn : 0 < ν) (C A χ U : ℝ) : 0 ≤ loadRate C ν A χ U := by
  unfold loadRate
  positivity

theorem loadConst_nn (hn : 0 < ν) (C A χ U : ℝ) : 0 ≤ loadConst C ν A χ U := by
  unfold loadConst linearBudget
  positivity

theorem Dual.projectedWork_le (hd : Dual ρ C) (H : Cutoff ρ) (hn : 0 < ν) (hc : 0 ≤ χ)
    (hm : 0 < m) (h : 2*m ≤ n) (hz : NoiseBound ρ D M U n q) (A : ℝ) (p : Phase) :
    linearWork ρ ν A m p + projectedWork ρ A χ D M m n p q +
      (ν/4*gradAt ρ m p + χ/4*fourthAt ρ n p) ≤
      loadRate C ν A χ U*‖p‖^2 + loadConst C ν A χ U +
        ν*(gradAt ρ n p - gradAt ρ m p) + χ*fourthGap ρ m n p := by
  have h' : m ≤ n := by omega
  obtain ⟨hv,hw,_⟩ := interpolate H hm h' p
  have hs : slice ρ n p = gridAt ρ M n (p+q) - gridAt ρ M n q := by
    rw [gridAt_diff H (by omega),add_sub_cancel_right]
  have hu := hd.low_flux (by unfold quadN; omega) hn hc hv hw (sq_nonneg _) hs
    hz.1 hz.2.1 hz.2.2 A
  have he : two (offsetWave ρ m n p * offsetWave ρ m n p)^2 = fourthGap ρ m n p := by
    rw [offsetWave_sq H hm h',sq_sqrt (fourthGap_nn _ _ _ _)]
  rw [projectedWork,test_linear H hm h M,test_cubic H h']
  unfold offsetWave at he
  rw [he] at hu
  have hg : one (liftLow ρ m n p)^2 + one (slice ρ n p)^2 ≤ 12*gradAt ρ n p :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (three_grad H hm h p)
  unfold loadRate loadConst fourthAt
  linarith only [hu,linearWork_le H hn m A p,
    mul_le_mul_of_nonneg_left hg hn.le,
    mul_le_mul_of_nonneg_left (grad_nested H hm h p) hn.le]

end Kawasaki.Energy

