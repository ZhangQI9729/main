import Kawasaki.ProductWeights

/-! A summable majorant for the positive × negative regularity case. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {a s : ℝ}

def mixedWeights (s a : ℝ) (l : ℕ) (p : ℕ × ℕ) :=
  if p.2 ≤ p.1+l+8 then dyadicWeight (-s) p.1 * dyadicWeight a p.2 else 0

theorem mixedWeights_nonneg (s a : ℝ) (l : ℕ) (p : ℕ × ℕ) : 0 ≤ mixedWeights s a l p := by
  rw [mixedWeights]; split
  · exact mul_nonneg (weight_pos _ _).le (weight_pos _ _).le
  exact le_rfl

theorem mixedWeights_finite (s a : ℝ) (i l : ℕ) :
    ∀ j ∉ range (i+l+8+1), mixedWeights s a l (i,j) = 0 :=
  fun j hj => if_neg (by rw [mem_range] at hj; exact not_le.mpr (by omega : i+l+8 < j))

theorem mixedWeights_row (ha : 0 < a) (s : ℝ) (i l : ℕ) :
    ∑' j, mixedWeights s a l (i,j) ≤
      dyadicWeight (a-s) i * (dyadicWeight a l * (dyadicWeight a 9 / (2^a-1))) := by
  have h1 := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) ha
  rw [tsum_eq_sum (mixedWeights_finite s a i l)]
  have he (j) (hj : j ∈ range (i+l+8+1)) :
      mixedWeights s a l (i,j) = dyadicWeight (-s) i * dyadicWeight a j :=
    if_pos (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [sum_congr rfl he, ← mul_sum]
  have hh : ∑ j ∈ range (i+l+8+1), dyadicWeight a j ≤ dyadicWeight a (i+l+9)/(2^a-1) := by
    unfold dyadicWeight
    rw [geom_sum_eq h1.ne']
    exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by linarith)
  apply (mul_le_mul_of_nonneg_left hh (weight_pos _ _).le).trans
  rw [weight_level_add,weight_level_add,sub_eq_add_neg a s,weight_add]
  exact le_of_eq (by ring)

theorem mixed_rule (ha : 0 < a) (hs : a < s) : ∃ C, ProductRule s (-a) C := by
  have ht := sub_neg.mpr hs
  have hw := weight_summable ht
  have hd := weight_tsum_pos ht
  have he := weight_pos a 9
  have hp := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) ha)
  let D := dyadicWeight a 9 / (2^a-1)
  have hD : 0 < D := div_pos he hp
  refine ⟨(∑' i, dyadicWeight (a-s) i)*D,⟨by positivity,fun l => ?_⟩⟩
  have hrow := mixedWeights_row ha s (l := l)
  have hmajor := hw.mul_right (dyadicWeight a l * D)
  have hsm := hmajor.of_nonneg_of_le (fun i => tsum_nonneg fun j =>
    mixedWeights_nonneg s a l (i,j)) hrow
  have hf : Summable (mixedWeights s a l) :=
    (summable_prod_of_nonneg (mixedWeights_nonneg s a l)).mpr
      ⟨fun i => summable_of_ne_finset_zero (mixedWeights_finite s a i l),hsm⟩
  refine ⟨_,mixedWeights_nonneg s a l,hf,?_,?_⟩
  · rw [hf.tsum_prod,neg_neg]
    apply (hsm.tsum_le_tsum hrow hmajor).trans
    rw [tsum_mul_right]
    exact le_of_eq (by ring)
  · intro i j hij
    rw [neg_neg,mixedWeights,if_pos hij.1]

end Kawasaki
