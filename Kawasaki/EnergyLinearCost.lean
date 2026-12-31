import Kawasaki.EnergyLinearQuartic

/-! A continuous remainder bounds the fourth power of each projected real mean-zero field. -/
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

def roughCost (C : ℝ) (z : Rough H) := penalty (threshold C 1 1) (fieldSize z) 0 0 * ‖loc z‖^2

theorem roughCost_cont (C : ℝ) : Continuous (roughCost (H:=H) C) := by
  have hc := loc_cont H
  unfold roughCost penalty fieldSize
  fun_prop

theorem Dual.quartic_le (h : Dual ρ C) (hJ : 0 < J) (hz : RealAt 0 z) :
    quartic J z ≤ 2 * gradient J z + roughCost C z := by
  let p := project J z
  let N := quadN J
  let w := waves (2*J) N p
  have hn : 2*J ≤ N := by unfold N quadN; omega
  have he : w = valGrid J N z := by
    funext x
    rw [valGrid,nodes_waves H hJ hz.2 hz.1,zero_add]
    rfl
  have hw : size ρ w ≤ fieldSize z := by
    rw [he]; exact size_val hJ hn hz.2
  have ht : penalty (threshold C 1 1) (size ρ w) 0 0 ≤ penalty (threshold C 1 1) (fieldSize z) 0 0 := by
    have := size_nonneg ρ w
    unfold penalty
    gcongr
  have ha := h.fourth_power (by unfold N quadN; omega : 16 ≤ N) (mass_nn _ _) (waves_interp hn p)
  exact ha.trans (add_le_add (one_le_grad hn p)
    (mul_le_mul ht (mSq_le J z) (mSq_nn _ _) (penalty_nn _ _ le_rfl)))

end Kawasaki.Energy

