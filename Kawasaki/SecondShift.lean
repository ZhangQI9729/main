import Kawasaki.MixedSum

/-! The ℓ¹ cost of a second difference in an arbitrary direction follows from
the costs in the four pairs of coordinate directions. -/
open Finset
noncomputable section
namespace Kawasaki
variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem shiftCost_neg (p : G → ℝ) (v : G) :
    shiftCost p (-v) = shiftCost p v := by
  rw [shiftCost, ← Equiv.sum_comp (Equiv.addRight v) (fun x => |p (x + -v) - p x|),
    shiftCost]
  exact sum_congr rfl fun x _ => by simp [abs_sub_comm]

theorem shiftCost_zsmul (p : G → ℝ) (v : G) (j : ℤ) :
    shiftCost p (j • v) ≤ j.natAbs * shiftCost p v := by
  cases j with
  | ofNat n => simpa using shiftCost_nsmul p v n
  | negSucc n =>
    have he : Int.negSucc n • v = -((n+1) • v) := by
      change (-((↑(n+1:ℕ)):ℤ)) • v = _
      rw [neg_smul, natCast_zsmul]
    rw [he, shiftCost_neg]
    exact shiftCost_nsmul p v (n+1)

omit [Fintype G] in
theorem delta_comm (p : G → ℝ) (v w : G) : delta v (delta w p) = delta w (delta v p) := by
  funext x
  simp only [delta, add_right_comm x v w]
  ring

variable {N : ℕ} {B γ R : ℝ} {z : Grid N} {K : Kac (Grid N)}

theorem shiftCost_support {p : Grid N → ℝ} (hγ : 0 < γ) (hs : K.Supported γ R)
    (hz : K.K 0 z ≠ 0) (hB : 0 ≤ B) (h : ∀ i, shiftCost p (axes N i) ≤ B) :
    shiftCost p z ≤ (2*|R|/γ) * B := by
  have hb := box_of_disk (x := samplePoint γ (centered z)) (hs _ hz)
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, samplePoint, abs_mul, abs_of_pos hγ,
    int_abs_cast] at hb
  have hlen : ((centered z).2.natAbs:ℝ) + (centered z).1.natAbs ≤ 2*|R|/γ := by
    rw [le_div_iff₀ hγ]
    linarith [hb.1,hb.2]
  conv_lhs => rw [← centered_cast z, index_axes]
  refine (shiftCost_add _ _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right hlen hB)
  rw [add_mul]
  exact add_le_add ((shiftCost_zsmul _ _ _).trans (mul_le_mul_of_nonneg_left
    (h 1) (Nat.cast_nonneg _))) ((shiftCost_zsmul _ _ _).trans
      (mul_le_mul_of_nonneg_left (h 0) (Nat.cast_nonneg _)))

theorem second_shift {p : Grid N → ℝ} (hγ : 0 < γ) (hs : K.Supported γ R)
    (hz : K.K 0 z ≠ 0) (hB : 0 ≤ B)
    (h : ∀ i j, shiftCost (delta (axes N i) p) (axes N j) ≤ B) :
    shiftCost (delta z p) z ≤ (2*|R|/γ)^2 * B := by
  rw [sq, mul_assoc]
  apply shiftCost_support hγ hs hz (by positivity)
  intro i
  change ∑ x, |delta (axes N i) (delta z p) x| ≤ _
  rw [delta_comm]
  exact shiftCost_support hγ hs hz hB (h i)

namespace Kac
variable {k : Kac G}

def defect (k : Kac G) (p : G → ℝ) := p - k.apply p

theorem row_even (ht : k.TranslationInvariant) (z : G) : k.K 0 (-z) = k.K 0 z := by
  rw [← ht 0 (-z) z, zero_add, neg_add_cancel, k.symm]

theorem defect_central (ht : k.TranslationInvariant) (p : G → ℝ) (x : G) :
    -2*k.defect p x = ∑ z, k.K 0 z * delta z (delta z p) (x-z) := by
  have he : ∑ z, k.K 0 z * p (x-z) = avg (k.K 0) p x := by
    rw [← Equiv.sum_comp (Equiv.neg G) (fun z => k.K 0 z * p (x-z))]
    simp only [Equiv.neg_apply, row_even ht, sub_neg_eq_add, avg]
  simp only [delta, sub_add_cancel, mul_sub, sum_sub_distrib, he, ← sum_mul, mass,
    one_mul, defect, Pi.sub_apply, k.apply_avg ht]
  unfold avg
  ring

theorem defect_delta (ht : k.TranslationInvariant) (v : G) (f : G → ℝ) :
    delta v (k.defect f) = k.defect (delta v f) := by
  rw [defect, defect, k.apply_avg ht, k.apply_avg ht, avg_delta]
  ext x; simp only [delta, Pi.sub_apply]; ring

theorem defect_avg (ht : k.TranslationInvariant) (p f : G → ℝ) :
    avg p (k.defect f) = k.defect (avg p f) := by
  rw [defect, defect, k.apply_avg ht, k.apply_avg ht, avg_sub, avg_swap]

end Kac
end Kawasaki
