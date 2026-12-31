import Kawasaki.MildAnnulus

/-! Exact scaling of the fourth-order heat symbol and its spatial derivatives on a block. -/
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
open Finset
variable {F : ℝ → Spectrum} {z : Spectrum} {f : ℝ → ℝ} {r T : ℝ}

variable {P g : Plane → ℝ} {c d γ : ℝ} {L : ℝ} {m : ℕ}
open scoped ComplexConjugate

def heat (m : ℕ) (s : ℝ) (u : Spectrum) : Spectrum := fun k =>
  ((omega k^m * exp (-(omega k)^2*s) : ℝ) : ℂ)*u k

def heatCost (m j : ℕ) (s : ℝ) := ((2*width j)^2)^m * exp (-(width j)^4*(s/2))

theorem heatCost_pos (m j : ℕ) (s : ℝ) : 0 < heatCost m j s := by
  have hw := width_pos j
  unfold heatCost
  positivity

theorem ring_coeff (h : Cutoff ρ) (hk : k ≠ 0) (hb : band ρ j k ≠ 0) (s : ℝ) (m : ℕ) :
    omega k^m * exp (-(omega k)^2*s) =
      heatCost m j s * cutSymbol (damp (ringSymbol ρ m) ringRate (s*(2*width j)^4))
        (2*width j) k := by
  have hw := width_pos j
  have he : radialRate (samplePoint (2*width j)⁻¹ k) * (2*width j)^2 = omega k := by
    rw [radialRate,sample_sq,omega_len]; field_simp
  rw [cutSymbol,damp,ringSymbol,ring_one h hk hb,one_mul,heatCost,ringRate]
  set r := radialRate (samplePoint (2*width j)⁻¹ k)
  rw [mul_mul_mul_comm,← mul_pow,mul_comm _ r,he,← exp_add]
  congr 2
  rw [← he]
  ring

theorem heat_block (h : Cutoff ρ) (hu : u 0 = 0 ∨ m ≠ 0) (s : ℝ) (j : ℕ) :
    block ρ j (heat m s u) = (heatCost m j s : ℂ) • block ρ j
      (cutSpectrum (damp (ringSymbol ρ m) ringRate (s*(2*width j)^4)) (2*width j) u) := by
  ext1 x
  simp only [block,ContinuousMap.smul_apply,smul_eq_mul,trigSum_eval,heat,cutSpectrum,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases hb : band ρ j k = 0
  · simp [hb]
  by_cases hk : k = 0
  · subst k
    rcases hu with h0|h0
    · simp [h0]
    simp [cutSymbol,damp,ringSymbol,radialRate,samplePoint,omega_len,h0]
  rw [ring_coeff h hk hb s m,Complex.ofReal_mul]
  ring

end Kawasaki.Comparison

