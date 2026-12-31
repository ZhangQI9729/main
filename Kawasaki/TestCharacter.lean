import Kawasaki.WeakDistributions
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Derivative bounds for the Fourier characters in the classical smooth test topology. -/
open MeasureTheory Filter Real UnitAddTorus
open scoped Topology ContDiff Real
noncomputable section
namespace Kawasaki.TorusDist
variable {u : Spectrum} {f : C(Torus,ℂ)} {k : Frequency} {m : ℕ}

def phase (k : Frequency) : Plane →L[ℝ] ℂ :=
  (2 * (π:ℂ) * Complex.I * k.1) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
  (2 * (π:ℂ) * Complex.I * k.2) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem phase_apply (k : Frequency) (x : Plane) :
    phase k x = 2 * (π:ℂ) * Complex.I * k.1 * x.1 +
      2 * (π:ℂ) * Complex.I * k.2 * x.2 := rfl

theorem lift_char (k : Frequency) (x : Plane) :
    charT k (wrapT x) = Complex.exp (phase k x) := by
  simp only [charT,mFourier,ContinuousMap.coe_mk,Fin.prod_univ_two,wrapT,coord,
    if_true,one_ne_zero,if_false,fourier_coe_apply,Complex.ofReal_one,div_one,
    phase_apply,Complex.exp_add]

theorem phase_bound (k : Frequency) : ‖phase k‖ ≤ 4*π*(1+freqLen k) := by
  have hn := freqLen_nonneg k
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [phase_apply]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat,abs_of_pos pi_pos,
    Complex.norm_I,mul_one,Complex.norm_intCast]
  have hx : |x.1| ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_sup_left
  have hy : |x.2| ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_sup_right
  have h₁ : |(k.1:ℝ)| ≤ 1+freqLen k :=
    (coord_le_freqLen k 0).trans (le_add_of_nonneg_left zero_le_one)
  have h₂ : |(k.2:ℝ)| ≤ 1+freqLen k :=
    (coord_le_freqLen k 1).trans (le_add_of_nonneg_left zero_le_one)
  rw [show 4 * π * (1+freqLen k) * ‖x‖ =
    2*π*(1+freqLen k)*‖x‖ + 2*π*(1+freqLen k)*‖x‖ by ring]
  gcongr

end Kawasaki.TorusDist

