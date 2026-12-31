import Kawasaki.IntegralUniqueness

/-! The L⁸ norm on an increasing family of time windows. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}

variable {f g : ℝ → ℝ} {T : ℝ}

def eighth (f : ℝ → ℝ) (t : ℝ) := total (fun r => f r ^ 8) t ^ ((8:ℝ)⁻¹)

theorem eighth_nonneg (f : ℝ → ℝ) (t : ℝ) : 0 ≤ eighth f t :=
  Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _

theorem eighth_pow (f : ℝ → ℝ) (t : ℝ) : eighth f t ^ 8 = total (fun r => f r ^ 8) t := by
  unfold eighth
  rw [← Nat.cast_ofNat (R := ℝ) (n := 8)]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) (by norm_num)

theorem eight_int (hf : MemLp f 8 (timeLaw T)) :
    Integrable (fun r => f r ^ 8) (timeLaw T) := by
  have hi := (show MemLp f (↑(8:ℕ)) (timeLaw T) by simpa using hf).integrable_norm_pow
    (by norm_num)
  simpa only [Real.norm_eq_abs,show (8:ℕ) = 2*4 from rfl,(even_two_mul 4).pow_abs] using hi

theorem eighth_mono (hf : MemLp f 8 (timeLaw T)) (ht : t ≤ T) :
    eighth f t ≤ eighth f T := by
  apply Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
  · exact total_mono (eight_int hf) (fun _ => by positivity) ht le_rfl
  positivity

theorem eighth_zero (hT : 0 ≤ T) (hf : MemLp f 8 (timeLaw T)) (hp : ∀ t, 0 ≤ f t)
    (hg : MemLp g 8 (timeLaw T)) (hb : ∀ᵐ r ∂timeLaw T, f r ≤ g r * eighth f r) :
    ∀ t ≤ T, eighth f t = 0 := by
  have hz : total (fun r => f r ^ 8) T = 0 := by
    refine total_zero hT (eight_int hf) (fun _ => by positivity)
      (eight_int hg) (fun _ => by positivity) ?_
    filter_upwards [hb] with r hr
    simpa only [mul_pow,eighth_pow] using pow_le_pow_left₀ (hp r) hr 8
  have he : eighth f T = 0 := by
    rw [eighth,hz,Real.zero_rpow (by norm_num : (8:ℝ)⁻¹ ≠ 0)]
  exact fun t ht => le_antisymm ((eighth_mono hf ht).trans_eq he) (eighth_nonneg _ _)

end Kawasaki.Comparison

