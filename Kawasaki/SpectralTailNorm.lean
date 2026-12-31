import Kawasaki.SpectralTail

/-! Exact ℓᵖ summability and tails for the planar symbol. Here a is 1−1/p. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Chaos
variable {N m : ℕ} {u v w f : Grid N → ℝ} {η L B J : ℝ}
variable {p R : ℝ}

def spectralPrice (B a : ℝ) := shellPrice B (1-a)⁻¹ ^ (1-a)

theorem spectralPrice_pos (hb : 0 < B) (ha : 0 < η) (ha' : η < 1) : 0 < spectralPrice B η :=
  rpow_pos_of_pos (shellPrice_pos hb ((one_lt_inv₀ (sub_pos.mpr ha')).mpr (by linarith))) _

theorem countNorm_mono (hu : ∀ k, 0 ≤ u k) (hle : ∀ k, u k ≤ v k) {a : ℝ} (ha : 0 < a) :
    countNorm a u ≤ countNorm a v :=
  rpow_le_rpow (sum_nonneg fun i _ => rpow_nonneg (hu i) _)
    (sum_le_sum fun i _ => rpow_le_rpow (hu i) (hle i) (inv_nonneg.mpr ha.le)) ha.le

theorem far_count (hw : ∀ k, 0 ≤ w k) (he : ∀ k, w k ≤ B/(1+freqLen (centered k))^2)
    (hb : 0 < B) (hR : 1 ≤ R) (ha : 0 < η) (ha' : η < 1) :
    countNorm (1-η) (farPart w R) ≤ spectralPrice B η * R^(-2*η) := by
  have hy := sub_pos.mpr ha'
  have hp := (one_lt_inv₀ hy).mpr (show 1-η < 1 by linarith)
  have hr := zero_lt_one.trans_le hR
  refine (rpow_le_rpow (sum_nonneg fun i _ => rpow_nonneg (farPart_nonneg hw R i) _)
    (annuli_sum hw he hb hR hp) hy.le).trans_eq ?_
  rw [mul_rpow (shellPrice_pos hb hp).le (by positivity),← rpow_mul hr.le,
    show (2-2*(1-η)⁻¹)*(1-η) = -2*η by
      rw [sub_mul,mul_assoc 2 (1-η)⁻¹,inv_mul_cancel₀ hy.ne'];ring]
  rfl

def freqTail (w : Grid N → ℝ) (R : ℝ) (k : Grid N) :=
  if R < freqLen (centered k) then w k else 0

theorem freqTail_nonneg (hw : ∀ k, 0 ≤ w k) (R : ℝ) (k : Grid N) : 0 ≤ freqTail w R k := by
  unfold freqTail
  split
  · exact hw k
  exact le_rfl

theorem freqTail_count (hw : ∀ k, 0 ≤ w k) (he : ∀ k, w k ≤ B/(1+freqLen (centered k))^2)
    (hb : 0 < B) (hR : 1 ≤ R) (ha : 0 < η) (ha' : η < 1) :
    countNorm (1-η) (freqTail w R) ≤ spectralPrice B η * R^(-2*η) := by
  refine (countNorm_mono (freqTail_nonneg hw R) ?_ (sub_pos.mpr ha')).trans
    (far_count hw he hb hR ha ha')
  intro k
  unfold freqTail
  split
  · exact (show farPart w R k = w k from if_pos (by linarith)).ge
  exact farPart_nonneg hw _ _

theorem spectral_count (hw : ∀ k, 0 ≤ w k) (he : ∀ k, w k ≤ B/(1+freqLen (centered k))^2)
    (hb : 0 < B) (ha : 0 < η) (ha' : η < 1) :
    countNorm (1-η) w ≤ spectralPrice B η := by
  simpa only [farPart_one,Real.one_rpow,mul_one] using
    far_count hw he hb le_rfl ha ha'

end Kawasaki.Chaos

