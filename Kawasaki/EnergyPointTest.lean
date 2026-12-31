import Kawasaki.EnergyTestMajorant

/-! A pointwise estimate of actual Wick coefficients by phase energies. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}

theorem panel_nn (K D χ : ℝ) (J : ℕ) (z : Rough H) (p q : Phase) :
    0 ≤ panel K D χ J z p q := by
  have hh (p : Phase) : 0 ≤ fund ρ J p :=
    add_nonneg (mul_nonneg (by norm_num) (grad_nn _ _)) (sq_nonneg _)
  unfold panel
  have hp := hh p
  have hq := hh q
  positivity

theorem test_panel (hz : RealAt M z) (hc : 0 < χ) (hJ : 0 < J) (hk : fieldSize z ≤ K)
    (D : ℝ) (p q : Phase) :
    testSize ρ (smoothVariance ρ D J) (gridAt ρ M J (loc z))
      (slice ρ J p) (slice ρ J q) ^ 2 ≤ panel K D χ J z p q := by
  have he : gridAt ρ M J (loc z) = valGrid J (quadN J) z := by
    rw [gridAt,loc_spec hz]; rfl
  rw [he,panel,powerSize,if_neg hc.ne']
  exact panel_aux (size_nonneg _ _) (size_nonneg _ _)
    (size_poly (m := 2) (by unfold quadN; omega) hz.2 D)
    ((size_val hJ (by unfold quadN; omega) hz.2).trans hk)
    (fund_bound _ _ _) (fund_bound _ _ _) rfl

def testFactor (C : ℝ) (i : RealMode) := 3*C*√(1+rate i)

theorem testFactor_nn (h : TestBound ρ C) (i : RealMode) : 0 ≤ testFactor C i :=
  mul_nonneg (mul_nonneg (by norm_num) h.pos.le) (sqrt_nonneg _)

theorem TestBound.point (h : TestBound ρ C) (hz : RealAt M z) (hc : 0 < χ)
    (hJ : 0 < J) (hi : i ∈ cut (2*J)) (hk : fieldSize z ≤ K) (D : ℝ) (p q : Phase) :
    |cubicAt ρ D M J i p - cubicAt ρ D M J i q| ≤ testFactor C i *
      (√(2*gradAt ρ J (p-q)) * √(panel K D χ J z (p-loc z) (q-loc z))) := by
  rw [cubicAt_diff H hi]
  apply (h.cube (by unfold quadN; omega) (gridAt_diff H hJ M p (loc z)).symm
    (gridAt_diff H hJ M q (loc z)).symm (gridAt_diff H hJ M p q).symm _ _).trans
  rw [testWave_one hi,mul_assoc (3*C*√(1+rate i))]
  have he := le_sqrt_of_sq_le (test_panel hz hc hJ hk D (p-loc z) (q-loc z))
  apply mul_le_mul_of_nonneg_left _ (testFactor_nn h i)
  apply (mul_le_mul_of_nonneg_left he (one_nonneg _)).trans
  exact mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (slice_one _ _ _)) (sqrt_nonneg _)

end Kawasaki.Energy

