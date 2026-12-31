import Kawasaki.WickPairError

/-! Smooth Wick maps on the same little spaces as the limiting field.
Both the cutoff map and its evaluations are continuous. -/
open Finset
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} (h : Cutoff ρ) (s a D : ℝ) (m J : ℕ)

def wickField (v : Little h s) :=
  encode h a (freqBox (2*m*J)) (wickApprox ρ D m J (coeff h s v))

theorem wickField_coeff (v : Little h s) :
    coeff h a (wickField h s a D m J v) = wickApprox ρ D m J (coeff h s v) :=
  coeff_finite h a (cutoffWick_support _ _ _ _ _)

theorem wickField_cont : Continuous (wickField h s a D m J) :=
  (encode_cont h a _).comp ((wickApprox_cont ρ D m J).comp (continuous_pi (coeff_cont h s)))

theorem wickField_grid {N : ℕ} (hJ : 0 < J) (hN : 2*m*J ≤ N) (f : Grid N → ℝ) :
    wickField h s a D m J (extendField h s f) =
      extendField h a (gridCutWick ρ m J (smoothVariance ρ D J) f) := by
  apply coeff_injective h a
  rw [wickField_coeff,extendField_fourier,extendField_fourier,h.cutoff_ext hJ m hN]
  rfl

def driftFunctional (ν A χ : ℝ) (S : Finset Frequency) (z : Spectrum)
    (v : Little h s) (u : Little h a) := driftTest ν A χ S z (coeff h s v) (coeff h a u)

theorem driftFunctional_diff (ν A χ : ℝ) (S : Finset Frequency) (z : Spectrum)
    (v : Little h s) (u r : Little h a) :
    driftFunctional h s a ν A χ S z v u - driftFunctional h s a ν A χ S z v r =
      χ * polyPair S (lapCoeff z) (coeff h a (u-r)) := by
  simp only [driftFunctional,driftTest,coeff_sub,polyPair,Pi.sub_apply,mul_sub,
    Complex.sub_re,sum_sub_distrib]
  ring

theorem driftFunctional_cut (ν A χ : ℝ) (S : Finset Frequency) (z : Spectrum) (v : Little h s) :
    driftFunctional h s a ν A χ S z v (wickField h s a D 3 J v) =
      cutoffDrift ρ D ν A χ S z J (coeff h s v) := by
  rw [driftFunctional,wickField_coeff]; rfl

end Kawasaki
