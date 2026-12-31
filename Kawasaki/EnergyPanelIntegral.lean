import Kawasaki.EnergyPointTest

/-! Uniform time integrals of the square majorant. -/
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
variable {F G V W : ℝ → ℝ} {Z₀ : ℝ → Rough H} {ε δ : ℝ}

def allowance (ν χ B : ℝ) := 2*(B/ν)+B/(χ/2)

theorem Spends.fund_bound (h : Spends ht ρ ν χ X B) (hn : 0 < ν) (hc : 0 < χ)
    (hJ : 0 < J) :
    ∫ t, fund ρ J (unfoldPath ht X t) ∂timeLaw T ≤ allowance ν χ B := by
  have hi := time_int ((gradAt_cont ρ J).comp (unfold_cont ht X)) T
  have hj := time_int ((fourthAt_cont ρ J).comp (unfold_cont ht X)) T
  unfold fund
  erw [integral_add (hi.const_mul 2) hj,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.grad_bound hn hc.le hJ) (by norm_num))
    (h.fourth_bound hn hc hJ)

def panelLimit (T K L ν χ B : ℝ) :=
  8*(T + L + (1+K^2)*(allowance ν χ B + allowance ν χ B))

theorem panel_cont (ht : 0 ≤ T) (K D χ : ℝ) (J : ℕ) (hz : Continuous Z₀)
    (X Y : Trajectory T) : Continuous (fun t =>
      panel K D χ J (Z₀ t) (unfoldPath ht X t) (unfoldPath ht Y t)) :=
  continuous_const.mul ((continuous_const.add (((power_cont H J χ D).comp hz).pow 8)).add
    (continuous_const.mul (((fund_cont ρ J).comp (unfold_cont ht X)).add
      ((fund_cont ρ J).comp (unfold_cont ht Y)))))

theorem panel_int (K : ℝ) (hz : Continuous Z₀)
    (hx : Spends ht ρ ν χ X B) (hy : Spends ht ρ ν χ Y B)
    (hn : 0 < ν) (hc : 0 < χ) (hJ : 0 < J)
    (hl : ∫ t, powerSize χ D J (Z₀ t)^8 ∂timeLaw T ≤ L) :
    ∫ t, panel K D χ J (Z₀ t) (unfoldPath ht X t) (unfoldPath ht Y t) ∂timeLaw T ≤
      panelLimit T K L ν χ B := by
  have hp := time_int (((power_cont H J χ D).comp hz).pow 8) T
  have hf (X : Trajectory T) := time_int ((fund_cont ρ J).comp (unfold_cont ht X)) T
  unfold panel panelLimit
  erw [integral_const_mul,integral_add ((integrable_const (1:ℝ)).add hp)
      (((hf X).add (hf Y)).const_mul (1+K^2)),integral_add (integrable_const _) hp,
    integral_const_mul,integral_add (hf X) (hf Y),time_const ht,mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hl)
    (mul_le_mul_of_nonneg_left (add_le_add (hx.fund_bound hn hc hJ)
      (hy.fund_bound hn hc hJ)) (by positivity))) (by norm_num)

end Kawasaki.Energy

