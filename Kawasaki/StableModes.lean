import Kawasaki.ModeCoordinates
import Kawasaki.FourierBrownian
import Kawasaki.OURecovery
import Kawasaki.InitialFourier

/-! §2 p:unique, stable equation. A weak solution of the field
martingale problem gives the integrated OU equation in each mode. -/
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

def damping (ν A : ℝ) (i : RealMode) := RealMode.rate i * (ν*RealMode.rate i - A)
def amplitude (a d : ℝ) (i : RealMode) := sigmaStar a d * Real.sqrt (RealMode.rate i)

theorem amplitude_pos (ha : 0 < a) (hd : 0 < d) (i : RealMode) : 0 < amplitude a d i :=
  mul_pos (sigmaStar_pos ha hd) (Real.sqrt_pos.mpr (RealMode.rate_pos _))

theorem amplitude_sq (ha : 0 < a) (hd : 0 < d) (i : RealMode) :
    amplitude a d i ^ 2 = 1/(a*d^2)*RealMode.rate i := by
  rw [amplitude,mul_pow,sigmaStar_sq ha hd,Real.sq_sqrt (RealMode.rate_pos _).le]

def modePath (Y : FieldVersions H W) (i : RealMode) (w : W) (t : ℝ) :=
  (RealMode.probe i).view H (-1) (Y.state zero_lt_one t w)

theorem mode_cont (Y : FieldVersions H W) (i : RealMode) (w : W) : Continuous (modePath Y i w) :=
  ((RealMode.probe i).view_cont _ _).comp (Y.state_cont zero_lt_one w)

theorem mode_eq (Y : FieldVersions H W) (i : RealMode) (w : W) (ht : 0 ≤ t) :
    modePath Y i w t = RealMode.read (coeff H (-1) (Y.field zero_lt_one t w)) i := by
  rw [modePath,Y.state_eq _ ht,RealMode.view]

theorem initial_eq (Y : FieldVersions H W) (i : RealMode) (w : W) :
    modePath Y i w 0 = RealMode.read (Y.initial w) i := mode_eq Y i w le_rfl

theorem mode_drift (ν A : ℝ) (i : RealMode) (x : Little H (-1)) (z : Little H (-(1/8))) :
    driftFunctional H (-1) (-(1/8)) ν A 0 (RealMode.probe i).support (RealMode.probe i).z x z =
      -damping ν A i * (RealMode.probe i).view H (-1) x := by
  simp only [driftFunctional,driftTest,zero_mul,add_zero,RealMode.probe,Probe.view,polyPair,
    Finset.sum_singleton,linearCoeff,mul_assoc,Complex.re_ofReal_mul,damping,RealMode.rate]
  ring

theorem mode_mp (Y : FieldVersions H W) (V : WickMap H) (ν A : ℝ) (i : RealMode) (w : W) (t : ℝ) :
    fieldMP Y V ν A 0 (RealMode.probe i) t w =
      modePath Y i w t - modePath Y i w 0 +
        damping ν A i * (∫ r in (0:ℝ)..t, modePath Y i w r) := by
  simp only [fieldMP,Probe.mp,fluctuation,Probe.drift,mode_drift,intervalIntegral.integral_const_mul,
    modePath,neg_mul,sub_neg_eq_add,intervalIntegral.integral_neg]

def driver (a d : ℝ) (i : RealMode) (B : ℝ≥0 → ℝ) (t : ℝ) := amplitude a d i * B t.toNNReal

def noises (N : Probe → ℝ → W → ℝ) (a d : ℝ) (w : W) (i : RealMode) (t : ℝ≥0) :=
  fourierNoise N a d i t.val w

omit m in
theorem driver_eq (N : Probe → ℝ → W → ℝ) (ha : 0 < a) (hd : 0 < d) (w : W) (i : RealMode)
    (ht : 0 ≤ t) : driver a d i (noises N a d w i) t = N (RealMode.probe i) t w := by
  unfold driver noises fourierNoise normalizedNoise
  rw [show t.toNNReal.val = t from Real.coe_toNNReal _ ht,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,← mul_assoc]
  rw [show sigmaStar a d * Real.sqrt (RealMode.rate i) = amplitude a d i from rfl,
    mul_inv_cancel₀ (amplitude_pos ha hd i).ne',one_mul]

omit [IsProbabilityMeasure P] in
theorem mode_equation (ha : 0 < a) (hd : 0 < d)
    (he : ∀ p, ∀ᵐ w ∂P, ∀ r, 0 ≤ r → N p r w = fieldMP Y V ν A 0 p r w) :
    ∀ᵐ w ∂P, ∀ i T, Equation (modePath Y i w) (driver a d i (noises N a d w i))
      (damping ν A i) T := by
  filter_upwards [ae_all_iff.mpr fun i => he (RealMode.probe i)] with w hw i T r hr
  rw [driver_eq N ha hd w i hr.1,hw i r hr.1,mode_mp]

end OU
end Kawasaki
