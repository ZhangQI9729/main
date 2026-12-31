import Kawasaki.SpectralInsert
import Kawasaki.ChaosRows

/-! Uniform annulus count on the finite grid, including radii not aligned with the grid. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Chaos
variable {N m : ℕ} {u v w f : Grid N → ℝ} {η L B J : ℝ}
variable {p R : ℝ}

def farPart (w : Grid N → ℝ) (R : ℝ) (k : Grid N) :=
  if R ≤ 1 + freqLen (centered k) then w k else 0

theorem farPart_nonneg (hw : ∀ k, 0 ≤ w k) (R : ℝ) (k : Grid N) : 0 ≤ farPart w R k := by
  unfold farPart
  split
  · exact hw k
  exact le_rfl

theorem farPart_one (w : Grid N → ℝ) : farPart w 1 = w := by
  funext k
  exact if_pos (le_add_of_nonneg_right (freqLen_nonneg _))

theorem annuli_one (hw : ∀ k, 0 ≤ w k) (he : ∀ k, w k ≤ B/(1+freqLen (centered k))^2)
    (hb : 0 ≤ B) (hR : 1 ≤ R) (hp : 1 < p) :
    ∑ k, farPart w R k ^ p ≤
      49 * B ^ p * R ^ (2-2*p) + ∑ k, farPart w (2*R) k ^ p := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hp' := zero_lt_one.trans hp
  let S := freqBox ⌈2*R⌉₊
  let E (i : Frequency) := if i ∈ S then (B/R^2)^p else 0
  have h (k : Grid N) : farPart w R k ^ p ≤ E (centered k) + farPart w (2*R) k ^ p := by
    by_cases hm : centered k ∈ S
    · have h₁ : farPart w R k ≤ B/R^2 := by
        unfold farPart
        split
        · exact (he k).trans (div_le_div_of_nonneg_left hb (by positivity)
            (pow_le_pow_left₀ hr.le ‹_› 2))
        positivity
      rw [show E (centered k) = (B/R^2)^p from if_pos hm]
      exact (rpow_le_rpow (farPart_nonneg hw _ _) h₁ hp'.le).trans
        (le_add_of_nonneg_right (rpow_nonneg (farPart_nonneg hw _ _) p))
    have ht : 2*R ≤ freqLen (centered k) := by
      by_contra! ha
      exact hm (mem_freqBox.mpr (inBox_of_freqLen (ha.le.trans (Nat.le_ceil _))))
    rw [show E (centered k) = 0 from if_neg hm,zero_add,farPart,farPart,
      if_pos (by linarith : R ≤ 1+freqLen (centered k)),
      if_pos (by linarith : 2*R ≤ 1+freqLen (centered k))]
  refine (sum_le_sum fun k _ => h k).trans ?_
  rw [sum_add_distrib,sum_centered N E]
  apply add_le_add_left
  simp only [E,← sum_filter,sum_const,nsmul_eq_mul]
  have hn := card_le_card (show (freqBox N).filter (· ∈ S) ⊆ S from
    fun _ e => (mem_filter.mp e).2)
  have hl : (S.card:ℝ) ≤ 49 * R ^ 2 := by
    rw [show S = freqBox _ from rfl,card_freqBox]
    push_cast
    have h₁ := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*R)
    have h₂ : 2*(⌈2*R⌉₊:ℝ)+1 ≤ 7*R := by linarith
    nlinarith [pow_le_pow_left₀ (by positivity) h₂ 2]
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hn).trans hl)
    (rpow_nonneg (by positivity) p)).trans_eq ?_
  rw [div_rpow hb (by positivity),rpow_sub hr,Real.rpow_two,Real.rpow_mul hr.le,Real.rpow_two]
  ring

end Kawasaki.Chaos

