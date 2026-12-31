import Kawasaki.EnergyGalerkinGradient

/-! Equicontinuity on every bounded set, with a constant independent of the spectral dimension. -/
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

theorem LinearReference.galerkin_lip (hz : LinearReference ht H M ν w Z)
    (hν : 0 < ν) (hc : 0 < χ) (D A U L : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, 0 < n → ‖sharpPowers H D n Z‖ ≤ U →
      ∀ p q, ‖p‖ ≤ L → ‖q‖ ≤ L →
      dist (diskRun ht ρ D M ν A χ n p w) (diskRun ht ρ D M ν A χ n q w) ≤ K * dist p q := by
  obtain ⟨C,hd⟩ := dual_exists H
  let G := gradEnvelope C ν A χ M U T L ‖Z‖
  let F := differenceFactor C ν A χ (sharpCap M U)
  refine ⟨√(exp (F*(T+(G+G)))),by positivity,?_⟩
  intro n hn hu p q hp hq
  have he (j s) : ‖sharpPowers H D n Z j s‖ ≤ U :=
    ((sharpPowers H D n Z j).norm_coe_le_norm s).trans ((norm_le_pi_norm _ j).trans hu)
  have hx := (hz.diskRun_solution hn hν hc D A p).shift hz hn
  have hy := (hz.diskRun_solution hn hν hc D A q).shift hz hn
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro s
  have hl := hx.lipschitz hy H hd hn hν hc.le he s
  rw [ContinuousMap.sub_apply,ContinuousMap.sub_apply,sub_sub_sub_cancel_right,diskPhase_sub] at hl
  have hu' := (le_add_of_nonneg_right (mul_nonneg hν.le (gradTime_nn _ _ _))).trans hl
  have hs := hu'.trans (mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (add_le_add s.property.2 (add_le_add (hx.gradient_bound H hd hn hν hc he hp s)
      (hy.gradient_bound H hd hn hν hc he hq s))) (differenceFactor_pos hν _ _ _ _).le))
        (pow_le_pow_left₀ (norm_nonneg _) (diskPhase_norm n (p-q)) 2) (sq_nonneg _) (exp_pos _).le)
  rw [dist_eq_norm,dist_eq_norm]
  simpa only [Real.sqrt_mul (exp_pos _).le,Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hs

end Kawasaki.Energy

