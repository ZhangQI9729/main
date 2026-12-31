import Kawasaki.StableLaw
import Kawasaki.ConvolutionLaw
import Kawasaki.AuxFrequency

/-! The one-mode Gaussian covariance computed from the actual
damping and conservative noise normalization of e:coeff. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}
variable {a d ν A χ m₀ : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}
variable {T t s : ℝ}
namespace OU
open ProbeMartingales

def equilibriumVar (a d ν A : ℝ) (i : RealMode) :=
  (1/(a*d^2))/(2*(ν*RealMode.rate i-A))

def incrementVar (a d ν A t : ℝ) (i : RealMode) :=
  (1/(a*d^2)*RealMode.rate i) * ∫ r in (0:ℝ)..t, kernel (damping ν A i) t r ^ 2

theorem stable_gap (hν : 0 < ν) (hA : A < 4*Real.pi^2*ν) (i : RealMode) :
    0 < ν*RealMode.rate i-A := by
  apply sub_pos.mpr
  rw [mul_comm ν]
  exact hA.trans_le (mul_le_mul_of_nonneg_right (lowest_omega i.1.nonzero) hν.le)

theorem damping_pos (hν : 0 < ν) (hA : A < 4*Real.pi^2*ν) (i : RealMode) :
    0 < damping ν A i := mul_pos (RealMode.rate_pos i) (stable_gap hν hA i)

theorem equilibriumVar_pos (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν)
    (hA : A < 4*Real.pi^2*ν) (i : RealMode) : 0 < equilibriumVar a d ν A i :=
  div_pos (by positivity) (mul_pos (by norm_num) (stable_gap hν hA i))

theorem incrementVar_nonneg (ha : 0 < a) (hd : 0 < d) (ht : 0 ≤ t) (ν A : ℝ) (i : RealMode) :
    0 ≤ incrementVar a d ν A t i :=
  mul_nonneg (mul_nonneg (by positivity) (RealMode.rate_pos i).le)
    (intervalIntegral.integral_nonneg ht fun _ _ => sq_nonneg _)

theorem incrementVar_eq (hν : 0 < ν) (hA : A < 4*Real.pi^2*ν) (a d t : ℝ) (i : RealMode) :
    incrementVar a d ν A t i =
      equilibriumVar a d ν A i * (1 - kernel (damping ν A i) t 0 ^ 2) := by
  rw [incrementVar,variance_integral (damping_pos hν hA i),equilibriumVar]
  have hi := RealMode.rate_pos i
  rw [show 2*damping ν A i = RealMode.rate i * (2*(ν*RealMode.rate i-A)) by
    unfold damping; ring]
  rw [mul_assoc,div_mul_eq_div_div _ (RealMode.rate i),← mul_div_assoc (RealMode.rate i),
    mul_div_cancel₀ _ hi.ne']
  ring

theorem incrementVar_limit (hν : 0 < ν) (hA : A < 4*Real.pi^2*ν) (a d : ℝ) (i : RealMode) :
    Tendsto (fun t => incrementVar a d ν A t i) atTop (𝓝 (equilibriumVar a d ν A i)) := by
  simp_rw [incrementVar_eq hν hA]
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
    ((decay (damping_pos hν hA i)).pow 2)).const_mul (equilibriumVar a d ν A i)

end OU
end Kawasaki
