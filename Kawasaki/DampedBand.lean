import Kawasaki.DampingIntegral

/-! Scalar variation of constants gives a bound in each mode.
On a band we can use a common time kernel before summing. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
open Finset
variable {F : ℝ → Spectrum} {z : Spectrum} {f : ℝ → ℝ} {r T : ℝ}

def MildBound (ν t : ℝ) (z : Spectrum) (F : ℝ → Spectrum) :=
  ∀ k, ‖z k‖ ≤ omega k * ∫ r in Ioc 0 t, relax (ν*omega k^2) t r * ‖F r k‖

theorem damped_int (hb : 0 ≤ b) (hi : Integrable f (timeLaw t)) :
    Integrable (fun r => relax b t r * f r) (timeLaw t) := by
  refine hi.bdd_mul (c := 1) (relax_cont b t).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_eq_abs,abs_of_pos (relax_pos _ _ _)]
  exact relax_le hb hr.2

def rateCost (j : ℕ) := 16*π^2 * width j ^ 2

theorem rateCost_pos (j : ℕ) : 0 < rateCost j := by
  have := width_pos j
  unfold rateCost; positivity

theorem one_band (h : Cutoff ρ) (hν : 0 ≤ ν) (j : ℕ) (hr : r ≤ t) (F : Spectrum) (k : Frequency) :
    ‖(band ρ j k:ℂ)‖ * (omega k * (relax (ν*omega k^2) t r * ‖F k‖)) ≤
      rateCost j * (relax (ν*width j^4) t r * ‖(band ρ j k:ℂ)*F k‖) := by
  by_cases hb : band ρ j k = 0
  · simp [hb]
  have := rateCost_pos j
  have := relax_pos (ν*width j^4) t r
  by_cases hk : k = 0
  · subst k; rw [omega_len,freqLen_zero]; simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,zero_mul]; positivity
  obtain ⟨hl,hu⟩ := band_rate h hk hb
  have hd : relax (ν*omega k^2) t r ≤ relax (ν*width j^4) t r := by
    apply relax_mono _ hr
    rw [show width j ^ 4 = (width j ^ 2)^2 by ring]
    gcongr
  have h₁ := relax_pos (ν*omega k^2) t r
  have h₂ := omega_nonneg k
  rw [norm_mul,mul_left_comm (relax (ν*width j^4) t r),mul_left_comm (rateCost j)]
  unfold rateCost
  gcongr

end Kawasaki.Comparison

