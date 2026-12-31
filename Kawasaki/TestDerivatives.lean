import Kawasaki.TestCharacter

/-! Uniform bounds on every iterated Fréchet derivative of each Fourier wave. -/
open MeasureTheory Filter Real UnitAddTorus
open scoped Topology ContDiff Real
noncomputable section
namespace Kawasaki.TorusDist
variable {u : Spectrum} {f : C(Torus,ℂ)} {k : Frequency} {m : ℕ}

def slope (k : Frequency) : ℂ →L[ℝ] (Plane →L[ℝ] ℂ) :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (phase k)).restrictScalars ℝ

theorem slope_le (k : Frequency) : ‖slope k‖ ≤ ‖phase k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  change ‖z • phase k‖ ≤ _
  rw [norm_smul,mul_comm]

def wave (k : Frequency) (x : Plane) := charT k (wrapT x)

theorem derivative_wave (k : Frequency) : fderiv ℝ (wave k) = slope k ∘ wave k := by
  funext x
  unfold wave
  simp_rw [lift_char]
  exact ((phase k).hasFDerivAt.cexp).fderiv

theorem wave_derivatives (k : Frequency) (m : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ m (wave k) x‖ ≤ (4*π*(1+freqLen k))^m := by
  have hn := freqLen_nonneg k
  induction m with
  | zero => rw [norm_iteratedFDeriv_zero,wave,charT_abs,pow_zero]
  | succ m ih =>
    rw [← norm_iteratedFDeriv_fderiv,derivative_wave,pow_succ']
    have hf : ContDiff ℝ ∞ (wave k) := charT_smooth _
    apply ((slope k).norm_iteratedFDeriv_comp_left hf.contDiffAt
      (by exact_mod_cast (le_top : (m:ℕ∞) ≤ ⊤) : (m:WithTop ℕ∞) ≤ ∞)).trans
    exact mul_le_mul ((slope_le k).trans (phase_bound k)) ih (norm_nonneg _) (by positivity)

end Kawasaki.TorusDist

