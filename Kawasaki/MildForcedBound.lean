import Kawasaki.MildForcedBlock

/-! Endpoint B^{11/8}_{∞,∞} for an L⁸ time force in C^{-1/8}, leaving a strict gain over 5/4. -/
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

theorem forced_scale (hν : 0 < ν) (j : ℕ) :
    dyadicWeight (11/8) j * forcedCost ν j = 4*((ν/2)⁻¹)^((7:ℝ)/8) := by
  have hw := width_pos j
  rw [forcedCost,mul_inv,Real.mul_rpow (by positivity) (by positivity),
    Real.inv_rpow (by positivity : 0 ≤ width j^4),← Real.rpow_natCast_mul hw.le,
    ← Real.rpow_neg hw.le,weight_rpow,weight_rpow]
  have he : width j ^ ((11:ℝ)/8) * width j ^ 2 * width j ^ ((1:ℝ)/8) *
      width j ^ (-((4:ℕ)*(7/8:ℝ))) = 1 := by
    rw [← Real.rpow_two,← Real.rpow_add hw,← Real.rpow_add hw,← Real.rpow_add hw]
    norm_num
  refine Eq.trans ?_ ((congrArg (· * (4*((ν/2)⁻¹)^((7:ℝ)/8))) he).trans (one_mul _))
  unfold width
  ring

theorem forced_bound (H : Cutoff ρ) (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 ≤ t → ∀ {F : ℝ → Spectrum} {f : ℝ → ℝ},
      (∀ k, Integrable (fun r => F r k) (timeLaw t)) → MemLp f 8 (timeLaw t) →
      (∀ r, BesovBound ρ roughOrder (F r) (f r)) →
      BesovBound ρ (11/8) (convolution ν t F) (C*eighth f t) := by
  obtain ⟨C,hC,h⟩ := forced_block_bound H hν
  refine ⟨C*(4*((ν/2)⁻¹)^((7:ℝ)/8)),by positivity,?_⟩
  intro t ht F f hi hf hb j
  rw [blockSize]
  exact (mul_le_mul_of_nonneg_left (h ht hi hf hb j) (weight_pos _ _).le).trans_eq
    (by rw [← forced_scale hν j]; ring)

end Kawasaki.Comparison

