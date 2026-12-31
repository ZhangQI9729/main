import Kawasaki.SamplingPeak

/-! The exact three dyadic powers in the proof of (tails). -/
open MeasureTheory Real Filter
noncomputable section
namespace Kawasaki
open JumpSystem

def levelCost (T p C s M V U : ℝ) (j : ℕ) :=
  meshCost T (dyadicWeight (-6) j) p (C * dyadicWeight (s*p/4) j)
    (M * dyadicWeight 2 j)
    (lzCost p * ((dyadicWeight (-6) j * (V * dyadicWeight 4 j))^(p/2) +
      dyadicWeight (-6) j * (V * dyadicWeight 4 j) * (U * dyadicWeight (-1/2) j)^(p-2)))

theorem weight_power (s p : ℝ) (j : ℕ) :
    (dyadicWeight s j)^p = dyadicWeight (s*p) j := by
  rw [weight_rpow,weight_rpow,rpow_mul (by positivity)]

theorem weight_nonpos {s : ℝ} (hs : s ≤ 0) (j : ℕ) : dyadicWeight s j ≤ 1 := by
  rw [weight_rpow]
  exact rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) hs

theorem sample_count (l j : ℕ) :
    (Fintype.card (Grid (sampleSize l (2^(j+1)))) : ℝ) ≤ (24*l+1)^2 * dyadicWeight 2 j := by
  rw [sampleSize_card,weight_rpow,rpow_two,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  rw [pow_succ]
  have hh := one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2)
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) l)]

variable {T p C s M V U : ℝ}

theorem levelCost_nonneg (hT : 0 ≤ T) (hp : 2 ≤ p) (hc : 0 ≤ C)
    (hm : 0 ≤ M) (hv : 0 ≤ V) (hu : 0 ≤ U) (s : ℝ) (j : ℕ) :
    0 ≤ levelCost T p C s M V U j := by
  have := lzCost_pos hp
  unfold levelCost meshCost sampleCost
  simp only [weight_rpow]
  positivity

theorem levelCost_eq (hv : 0 ≤ V) (hu : 0 ≤ U) (j : ℕ) :
    (dyadicWeight (-s) j)^p * levelCost T p C s M V U j =
      (T+1)*2^p*C * dyadicWeight (6+s*p/4-s*p) j +
      (T+1)*2^p*2^p*M*2^p*2*lzCost p*V^(p/2) * dyadicWeight (8-p-s*p) j +
      (T+1)*2^p*2^p*M*2^p*2*lzCost p*V*U^(p-2) * dyadicWeight (7-p/2-s*p) j := by
  have h1 : dyadicWeight (-6) j * (V * dyadicWeight 4 j) = V * dyadicWeight (-2) j := by
    rw [mul_left_comm,← weight_add,show (-6:ℝ)+4 = -2 by norm_num]
  unfold levelCost meshCost sampleCost
  rw [h1,mul_rpow hv (weight_pos _ _).le,mul_rpow hu (weight_pos _ _).le,
    weight_power,weight_power,weight_power,div_eq_mul_inv (T+1),← weight_neg,neg_neg]
  have he (x y z : ℝ) (h : x+y=z) : dyadicWeight z j = dyadicWeight x j * dyadicWeight y j :=
    h ▸ weight_add x y j
  rw [he (-s*p) (6+s*p/4) _ (by ring : -s*p+(6+s*p/4)=6+s*p/4-s*p),
    he (-s*p) (6+(2+(-2)*(p/2))) _ (by ring : -s*p+(6+(2+(-2)*(p/2)))=8-p-s*p),
    he (-s*p) (6+(2+(-2+(-1/2)*(p-2)))) _ (by ring :
      -s*p+(6+(2+(-2+(-1/2)*(p-2))))=7-p/2-s*p)]
  simp only [weight_add]
  ring

theorem levelCost_summable (hv : 0 ≤ V) (hu : 0 ≤ U) (hp : 14 < p) (hs : 24 < s*p)
    (T C M : ℝ) :
    Summable (fun j => (dyadicWeight (-s) j)^p * levelCost T p C s M V U j) := by
  simp only [levelCost_eq hv hu]
  exact (((weight_summable (by linarith : 6+s*p/4-s*p < 0)).mul_left _).add
    ((weight_summable (by linarith : 8-p-s*p < 0)).mul_left _)).add
      ((weight_summable (by linarith : 7-p/2-s*p < 0)).mul_left _)

end Kawasaki
