import Kawasaki.DampedBand

/-! Summation before time integration keeps the full dyadic L²
gain from the negative regularity of the forcing. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
open Finset
variable {F : ℝ → Spectrum} {z : Spectrum} {f : ℝ → ℝ} {r T : ℝ}

theorem band_integrable (hν : 0 ≤ ν) (j : ℕ) (hi : Integrable (fun r => F r k) (timeLaw t)) :
    Integrable (fun r => relax (ν*width j^4) t r * ‖(band ρ j k:ℂ)*F r k‖) (timeLaw t) :=
  damped_int (by positivity) (hi.const_mul _).norm

theorem damped_mode (h : Cutoff ρ) (hν : 0 ≤ ν) (j : ℕ) (he : MildBound ν t z F)
    (hi : Integrable (fun r => F r k) (timeLaw t)) :
    ‖(band ρ j k:ℂ)*z k‖ ≤ rateCost j *
      ∫ r in Ioc 0 t, relax (ν*width j^4) t r * ‖(band ρ j k:ℂ)*F r k‖ := by
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (he k) (norm_nonneg _)).trans
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
  have hl := damped_int (show 0 ≤ ν*omega k^2 by positivity) hi.norm
  have hr := band_integrable (ρ := ρ) hν j hi
  refine integral_mono_ae ((hl.const_mul _).const_mul _) (hr.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hu using one_band h hν j hu.2 _ _

def bandCost (j : ℕ) := 5 * width j * dyadicWeight (1/8) j

theorem bandCost_pos (j : ℕ) : 0 < bandCost j :=
  mul_pos (mul_pos (by norm_num) (width_pos _)) (weight_pos _ _)

theorem forcing_mass (h : Cutoff ρ) (j : ℕ) (hf : BesovBound ρ roughOrder u B) :
    ∑ k ∈ shell j, ‖(band ρ j k:ℂ)*u k‖ ≤ bandCost j * B := by
  have hp := hf.block_le j
  rw [roughOrder,neg_neg] at hp
  exact (band_mass h j u).trans ((mul_le_mul_of_nonneg_left hp
    (mul_pos (by norm_num) (width_pos j)).le).trans_eq (mul_assoc _ _ _).symm)

theorem damped_sum (h : Cutoff ρ) (hν : 0 ≤ ν) (j : ℕ) (he : MildBound ν t z F)
    (hi : ∀ k, Integrable (fun r => F r k) (timeLaw t)) (hf : Integrable f (timeLaw t))
    (hb : ∀ r, BesovBound ρ roughOrder (F r) (f r)) :
    ‖block ρ j z‖ ≤ rateCost j * (bandCost j *
      ∫ r in Ioc 0 t, relax (ν*width j^4) t r * f r) := by
  apply (block_from_sum j z).trans
  apply (sum_le_sum (s := shell j) fun k _ => damped_mode h hν j he (hi k)).trans
  have hm (k : Frequency) (_ : k ∈ shell j) := band_integrable (ρ := ρ) hν j (hi k)
  rw [← mul_sum,← integral_finset_sum _ hm,← integral_const_mul (bandCost j)]
  refine mul_le_mul_of_nonneg_left ?_ (rateCost_pos _).le
  refine integral_mono_ae (integrable_finset_sum _ hm)
    ((damped_int (show 0 ≤ ν*width j^4 by positivity) hf).const_mul _) ?_
  filter_upwards with r
  rw [← mul_sum,mul_left_comm (bandCost j)]
  exact mul_le_mul_of_nonneg_left (forcing_mass h _ (hb r)) (relax_pos _ _ _).le

end Kawasaki.Comparison

