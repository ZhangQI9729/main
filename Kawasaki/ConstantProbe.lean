import Kawasaki.DistributionTransfer
import Kawasaki.TimeCovariance

/-! The constant test has no drift and zero predictable quadratic variation. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}

theorem TorusDist.ClassicalDual.eval_zero (u : ClassicalDual) : u.eval zeroTest = 0 := by
  have he : zeroTest = scaleTest 0 zeroTest := Subtype.ext (by ext; simp [scaleTest,zeroTest])
  exact (congrArg u.eval he).trans ((u.linear_continuous.smul 0 _).trans (zero_mul _))

namespace Probe

def one : Probe := ⟨{0},fun _ => 1⟩

theorem one_test : one.test = basis 0 := by
  apply Subtype.ext
  ext v
  simp [one,test,polynomial_value,realTest,trigSum_eval,basis_zero]

theorem gradient_one (i : Fin 2) : axisDerivative i (fun x => (one.test.val x).re) = 0 := by
  funext v
  simp [one_test,basis_zero,axisDerivative]

theorem lap_one : torusLap (fun x => (one.test.val x).re) = 0 := by
  funext v
  simp [torusLap,one_test,basis_zero,axisDerivative]

theorem zero_drift (ν A χ : ℝ) (x z : ClassicalDual) : one.weakDrift ν A χ x z = 0 := by
  have hl : one.lap = zeroTest := by
    apply Subtype.ext
    ext
    simp [lap_value,lap_one,zeroTest]
  have hd : one.linear ν A = zeroTest := by
    apply Subtype.ext
    ext
    simp [linear_value,torusLap,axisDerivative,zeroTest,one_test,basis_zero]
  simp [weakDrift,hl,hd,ClassicalDual.eval_zero]

theorem energy_one (a d : ℝ) : one.energy one a d = 0 := by
  simp [energy_integral,gradient_one]

omit m in
theorem mp_one (t : ℝ) (w : W) :
    one.distributionMP ν A χ D L t w =
      ((D t w).eval (basis 0)).re - ((D 0 w).eval (basis 0)).re := by
  simp only [distributionMP,one_test,zero_drift,intervalIntegral.integral_zero,sub_zero]

end Probe

end Kawasaki

