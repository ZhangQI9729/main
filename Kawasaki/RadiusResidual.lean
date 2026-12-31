import Kawasaki.RadiusPair

/-! Exact Fourier drift comparison at a real radius once the cubic support fits inside the grid. -/
open MeasureTheory InformationTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki
open JumpSystem
variable {a d b : ℝ} {ha : 0 < a} {ρ : Plane → ℝ} {H : Cutoff ρ}
    {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, ℝ → Ω n → Config (Grid (size n))}
    {M ν A χ : ℝ} {F : Plane → ℝ} {g R : ℝ}
    {hx : ∀ n, Equilibrium (K n) (β n) (m n) ha b (μ n) (X n)}
open Finset
variable {D : ℝ} {j : ℕ}
    {hv : ∀ n, |m n| ≤ (Fintype.card (Grid (size n)) : ℤ)}
    {hp : ∀ n, m n ≡ (Fintype.card (Grid (size n)) : ℤ) [ZMOD 2]}

def radiusDrift (ρ : Plane → ℝ) (D ν A χ : ℝ) (S : Finset Frequency) (z : Spectrum)
    (sharp : Bool) (J : ℝ) (u : Spectrum) :=
  driftTest ν A χ S z u (fourierT (Chaos.polynomialAt ρ D 3 sharp J u))

namespace Kac
variable {N : ℕ} (k : Kac (Grid N))

def radiusTest (ρ : Plane → ℝ) (D d b ν A χ : ℝ) (S : Finset Frequency)
    (z : Spectrum) (sharp : Bool) (J : ℝ) (σ : Config (Grid N)) :=
  radiusDrift ρ D ν A χ S z sharp J (fourierT (extension (fun x => (k.gridX d b σ x : ℂ))))

def radiusResidual (ρ : Plane → ℝ) (D d b ν A χ : ℝ) (S : Finset Frequency)
    (z : Spectrum) (sharp : Bool) (J : ℝ) :=
  k.limitingDrift (amplitude d b (mesh N)) (k.counterterm d b) ν A χ S z -
    k.radiusTest ρ D d b ν A χ S z sharp J

theorem radius_residual (H : Cutoff ρ) (D d b ν A χ : ℝ) {S : Finset Frequency}
    (hs : ∀ l ∈ S, -l ∈ freqBox N) (z : Spectrum) (sharp : Bool) {J : ℝ}
    (hJ : 0 < J) (hN : 3*⌈2*J⌉₊ ≤ N) (σ : Config (Grid N)) :
    k.radiusResidual ρ D d b ν A χ S z sharp J σ =
      χ * gridPair (mesh N) (k.radiusError ρ D d b 3 sharp J σ) (gridPoly N S (lapCoeff z)) := by
  have he := congrArg (coeff H (-1)) (Chaos.radius_grid H (-1) D 3 sharp hJ hN (k.gridX d b σ))
  rw [Chaos.powerAt_coeff,extendField_fourier,extendField_fourier] at he
  rw [radiusResidual,Pi.sub_apply,radiusTest,radiusDrift,driftTest,he,polyPair_grid _ hs,
    polyPair_grid _ hs,gridPoly_linear,gridPoly_lap,limitingDrift]
  simp only [radiusError,gridWick,gridX,gridPair,Pi.sub_apply,sub_mul,sum_sub_distrib]
  ring

def radiusGeneratorError (ρ : Plane → ℝ) (D β : ℝ) (ha : 0 < a) (d b ν A χ : ℝ)
    (S : Finset Frequency) (z : Spectrum) (sharp : Bool) (J : ℝ) :=
  (k.gridHeat β ha b).L (k.observable d b S z) - k.radiusTest ρ D d b ν A χ S z sharp J

theorem radius_generator (ρ : Plane → ℝ) (D β : ℝ) (ha : 0 < a) (d b ν A χ : ℝ)
    (S : Finset Frequency) (z : Spectrum) (sharp : Bool) (J : ℝ) :
    k.radiusGeneratorError ρ D β ha d b ν A χ S z sharp J =
      renormalizedError k β a d b (k.counterterm d b) ν A χ S z +
        k.radiusResidual ρ D d b ν A χ S z sharp J := by
  rw [radiusGeneratorError,gridHeat,heatSystem_L,radiusResidual,renormalizedError,sub_add_sub_cancel]
  rfl

end Kac

end Kawasaki

