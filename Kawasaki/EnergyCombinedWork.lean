import Kawasaki.EnergyLinearWork

/-! Coercivity of the difference for two arbitrary energy solutions. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}

theorem totalWork_le (hd : Dual ρ C) (hn : 0 < ν) (hc : 0 ≤ χ) (hm : 0 < m)
    (h : 2*m ≤ n) (hz : RealAt M z) (A D : ℝ) (p q : Phase) :
    linearWork ρ ν A m (p-q) + crossWork ρ D M χ m n p q ≤
      2*(1+2*growth C ν A χ D n z (gamma ρ n (p-loc z) (q-loc z)))*‖p-q‖^2 +
      ν*(gradAt ρ n (p-q)-gradAt ρ m (p-q)) +
      2*χ*mixedGap ρ m n (p-loc z) (q-loc z) := by
  have gl := linearWork_le H hn m A (p-q)
  have hg : 0 ≤ gradAt ρ n (p-q) := grad_nn _ _
  let R := penalty (threshold C ν χ) (fieldSize z) (powerSize χ D n z)
    (gamma ρ n (p-loc z) (q-loc z))
  have hr : 0 ≤ R := penalty_nn _ _ (gamma_nn _ _ _ _)
  have hb : crossWork ρ D M χ m n p q ≤
      ν/16*(12*gradAt ρ n (p-q) + 3*R*‖p-q‖^2) +
      2*χ*mixedGap ρ m n (p-loc z) (q-loc z) := by
    rcases hc.eq_or_lt with hχ|hχ
    · rw [crossWork,← hχ]; simp only [mul_zero,zero_mul,add_zero]
      positivity
    exact crossWork_le hd hn hχ hm h hz D p q
  rw [growth,Energy.factor]
  change _ ≤ 2*(1+2*(ν/16*R+4/ν*A^2))*‖p-q‖^2 + _ + _
  rw [show 4/ν = 4*(1/ν) by ring]
  linarith only [gl,hb,mul_nonneg hn.le hg,sq_nonneg ‖p-q‖,
    show 0 ≤ ν*R*‖p-q‖^2 by positivity,show 0 ≤ 1/ν*A^2*‖p-q‖^2 by positivity]

end Kawasaki.Energy

