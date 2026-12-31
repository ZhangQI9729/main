import Kawasaki.EnergyPanelIntegral

/-! Cauchy–Schwarz for the two nonnegative factors in the mode estimate. -/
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

theorem sqrt_cauchy (hf : Continuous F) (hg : Continuous G) (hh : Continuous V)
    (hf' : ∀ t, 0 ≤ F t) (hg' : ∀ t, 0 ≤ G t)
    (h : ∀ᵐ t ∂timeLaw T, |V t| ≤ K*(√(F t) * √(G t)))
    (hk : 0 ≤ K) (ha : ∫ t, F t ∂timeLaw T ≤ A) (hb : ∫ t, G t ∂timeLaw T ≤ B) :
    ∫ t, |V t| ∂timeLaw T ≤ K*(√A*√B) := by
  have hf2 : MemLp (fun t => √(F t)) 2 (timeLaw T) := by
    apply (memLp_two_iff_integrable_sq hf.sqrt.aestronglyMeasurable).mpr
    simpa only [sq_sqrt (hf' _)] using time_int hf T
  have hg2 : MemLp (fun t => √(G t)) 2 (timeLaw T) := by
    apply (memLp_two_iff_integrable_sq hg.sqrt.aestronglyMeasurable).mpr
    simpa only [sq_sqrt (hg' _)] using time_int hg T
  have hc := real_cauchy hf2 hg2
  simp only [abs_of_nonneg (sqrt_nonneg _),sq_sqrt (hf' _),sq_sqrt (hg' _)] at hc
  apply (integral_mono_ae (time_int hh.abs T)
    (time_int (continuous_const.mul (hf.sqrt.mul hg.sqrt)) T) h).trans
  simp only [Pi.mul_apply,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul (sqrt_le_sqrt ha)
    (sqrt_le_sqrt hb) (sqrt_nonneg _) (sqrt_nonneg _))) hk

end Kawasaki.Energy

