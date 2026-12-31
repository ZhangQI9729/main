import Kawasaki.WickReality

/-! The three smooth real tests in e:mp, including the signs of the bi-Laplacian and the linear term. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}

namespace Probe

def test (p : Probe) := polynomial p.support p.z

def lap (p : Probe) := polynomial p.support (lapCoeff p.z)

def linear (p : Probe) (ν A : ℝ) := polynomial p.support (linearCoeff ν A p.z)

theorem lap_value (p : Probe) (v : Torus) :
    p.lap.val v = (torusLap (fun x => (p.test.val x).re) v : ℂ) := by
  simp only [lap,test,polynomial_value,Complex.ofReal_re,lap_test]

theorem linear_value (p : Probe) (ν A : ℝ) (v : Torus) :
    (p.linear ν A).val v = ((-ν * torusLap (torusLap (fun x => (p.test.val x).re)) v
      - A * torusLap (fun x => (p.test.val x).re) v : ℝ) : ℂ) := by
  simp only [linear,test,polynomial_value,Complex.ofReal_re]
  exact congrArg Complex.ofReal (Kawasaki.drift_test _ _ _ _ _)

theorem energy_integral (p q : Probe) (a d : ℝ) :
    p.energy q a d = 1/(a*d^2) * ∑ i,
      ∫ v, axisDerivative i (fun x => (p.test.val x).re) v *
        axisDerivative i (fun x => (q.test.val x).re) v ∂haarTorus := by
  simp only [energy,gradientPair,test,polynomial_value,Complex.ofReal_re,axisDerivative,
    (testGradient_eq _ _ _ _).deriv]

def weakDrift (p : Probe) (ν A χ : ℝ) (x z : ClassicalDual) :=
  (x.eval (p.linear ν A)).re + χ * (z.eval p.lap).re

def weakMP (p : Probe) (ν A χ : ℝ) (Y : FieldVersions H W) (L : W × ℝ → Rough H)
    (t : ℝ) (w : W) :=
  ((Y.asDual t w).eval p.test).re - ((Y.asDual 0 w).eval p.test).re -
  ∫ u in (0:ℝ)..t, p.weakDrift ν A χ (Y.asDual u w) (classical (fromLittle H (1/8) (L (w,u))))

end Probe

theorem TorusDist.little_evaluation {s : ℝ} (hs : 0 < s) (x : Little H (-s))
    (hx : RealSpectrum (coeff H (-s) x)) (S : Finset Frequency) (z : Spectrum) :
    ((classical (fromLittle H s x)).eval (polynomial S z)).re =
      polyPair S z (coeff H (-s) x) := by
  have he := modes_little H hs.le x
  have hr : RealSpectrum (fromLittle H s x).modes := he.symm ▸ hx
  change ((fromLittle H s x).action _).re = _
  rw [polynomial_action _ hr,he,Complex.ofReal_re]

end Kawasaki

