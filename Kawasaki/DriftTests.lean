import Kawasaki.CutoffExtension
import Kawasaki.Equilibrium

/-! §6. Finite-mode drift functionals on the Fourier model of the
little spaces. The variance at the origin is excluded. -/
open Finset
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {N J : ℕ}

def freeVariance (D : ℝ) (k : Frequency) := if k = 0 then (0:ℝ) else (D*omega k)⁻¹

def smoothVariance (ρ : Plane → ℝ) (D : ℝ) (J : ℕ) :=
  ∑ k ∈ freqBox (2*J), cutSymbol ρ J k ^ 2 * freeVariance D k

def polyPair (s : Finset Frequency) (z u : Spectrum) :=
  ∑ k ∈ s, (z k * u (-k)).re

def lapCoeff (z : Spectrum) : Spectrum := fun k => (-omega k : ℝ)*z k

def linearCoeff (ν A : ℝ) (z : Spectrum) : Spectrum :=
  fun k => (-ν*omega k^2+A*omega k : ℝ)*z k

def driftTest (ν A χ : ℝ) (s : Finset Frequency) (z u H₃ : Spectrum) :=
  polyPair s (linearCoeff ν A z) u + χ * polyPair s (lapCoeff z) H₃

def wickApprox (ρ : Plane → ℝ) (D : ℝ) (m J : ℕ) (u : Spectrum) :=
  fourierT (cutoffWick ρ m J (smoothVariance ρ D J) u)

def cutoffDrift (ρ : Plane → ℝ) (D ν A χ : ℝ) (s : Finset Frequency)
    (z : Spectrum) (J : ℕ) (u : Spectrum) :=
  driftTest ν A χ s z u (wickApprox ρ D 3 J u)

theorem polyPair_cont (s : Finset Frequency) (z : Spectrum) : Continuous (polyPair s z) :=
  continuous_finset_sum _ fun _ _ =>
    Complex.continuous_re.comp (continuous_const.mul (continuous_apply _))

theorem polyPair_le (h : Cutoff ρ) (a : ℝ) (s : Finset Frequency) (z : Spectrum)
    (u : Little h a) :
    |polyPair s z (coeff h a u)| ≤ pairingCost a s z * ‖u‖ := by
  rw [polyPair,pairingCost,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun k _ => (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (coeff_norm _ _ _ _) (norm_nonneg _)

theorem wickApprox_cont (ρ : Plane → ℝ) (D : ℝ) (m J : ℕ) :
    Continuous (wickApprox ρ D m J) := by
  have hc : Continuous (cutSpectrum ρ J) :=
    continuous_pi fun _ => continuous_const.mul (continuous_apply _)
  have hl : Continuous (lowPass ρ J) := (trigSum_cont _).comp hc
  exact continuous_pi fun k => (fourierT_cont k).comp ((hermiteT_cont m _).comp hl)

theorem cutoffDrift_cont (ρ : Plane → ℝ) (D ν A χ : ℝ) (s : Finset Frequency)
    (z : Spectrum) (J : ℕ) : Continuous (cutoffDrift ρ D ν A χ s z J) :=
  (polyPair_cont _ _).add (continuous_const.mul
    ((polyPair_cont _ _).comp (wickApprox_cont ρ D 3 J)))

theorem polyPair_grid (f : Grid N → ℝ) {s : Finset Frequency}
    (hs : ∀ k ∈ s, -k ∈ freqBox N) (z : Spectrum) :
    polyPair s z (fourierT (extension (fun x => (f x : ℂ)))) =
      gridPair (mesh N) f (gridPoly N s z) := by
  unfold gridPoly
  rw [gridPair_sum]
  exact sum_congr rfl fun k hk => by rw [pair_wave,extension_coeff,if_pos (hs k hk),index_neg]

theorem gridPoly_lap (s : Finset Frequency) (z : Spectrum) :
    gridPoly N s (lapCoeff z) = testLap N s z := by
  funext x
  exact sum_congr rfl fun k _ => by
    simp [wave,lapCoeff,Complex.mul_re,Complex.mul_im]; ring

theorem gridPoly_linear (s : Finset Frequency) (z : Spectrum) (ν A : ℝ) :
    gridPoly N s (linearCoeff ν A z) =
      (fun x => -ν * testBiLap N s z x - A * testLap N s z x) := by
  funext x
  simp only [testBiLap,testLap,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by
    simp [wave,linearCoeff,Complex.mul_re,Complex.mul_im,sq]; ring

theorem extendField_fourier (h : Cutoff ρ) (a : ℝ) (f : Grid N → ℝ) :
    coeff h a (extendField h a f) = fourierT (extension (fun x => (f x : ℂ))) :=
  funext fun k => (extendField_coeff _ _ _ k).trans (extension_coeff _ _).symm

end Kawasaki
