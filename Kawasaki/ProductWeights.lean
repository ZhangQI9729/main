import Kawasaki.ProductSupport

/-! §2, l:mult. For an output level l, majorize the contributing pairs
by a summable array. These estimates are independent of any spatial grid. -/
open Finset Real
noncomputable section
namespace Kawasaki

structure ProductRule (s t C : ℝ) : Prop where
  pos : 0 < C
  majorant : ∀ l : ℕ, ∃ b : ℕ × ℕ → ℝ, (∀ p, 0 ≤ b p) ∧ Summable b ∧
    (∑' p, b p) ≤ C * dyadicWeight (-t) l ∧
    ∀ i j, Interacts i j l → dyadicWeight (-s) i * dyadicWeight (-t) j ≤ b (i,j)

theorem weight_level_add (s : ℝ) (i j : ℕ) :
    dyadicWeight s (i+j) = dyadicWeight s i * dyadicWeight s j := pow_add _ _ _

theorem weight_level_mono {s : ℝ} (hs : 0 ≤ s) {i j : ℕ} (hij : i ≤ j) :
    dyadicWeight s i ≤ dyadicWeight s j :=
  pow_le_pow_right₀ (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hs) hij

theorem weight_tsum_pos {s : ℝ} (hs : s < 0) :
    0 < ∑' j, dyadicWeight s j :=
  (weight_pos s 0).trans_le ((weight_summable hs).le_tsum 0 (fun _ _ => (weight_pos _ _).le))

def highWeight (s : ℝ) (l i : ℕ) : ℝ :=
  if l ≤ i+8 then dyadicWeight (-s) i else 0

theorem highWeight_nonneg (s : ℝ) (l i : ℕ) : 0 ≤ highWeight s l i := by
  rw [highWeight]; split
  · exact (weight_pos _ _).le
  exact le_rfl

theorem highWeight_sum {s : ℝ} (hs : 0 < s) (l : ℕ) :
    Summable (highWeight s l) ∧
      (∑' i, highWeight s l i) ≤
        dyadicWeight s 8 * dyadicWeight (-s) l * ∑' i, dyadicWeight (-s) i := by
  have hw := weight_summable (neg_neg_of_pos hs)
  have ht := hw.of_nonneg_of_le (highWeight_nonneg s l) (by
    intro i; rw [highWeight]; split
    · exact le_rfl
    exact (weight_pos _ _).le)
  refine ⟨ht,?_⟩
  have he (i : ℕ) : highWeight s l (i+(l-8)) =
      dyadicWeight (-s) (l-8) * dyadicWeight (-s) i := by
    rw [highWeight,if_pos (by omega),weight_level_add,mul_comm]
  have hz : ∑ i ∈ range (l-8), highWeight s l i = 0 :=
    sum_eq_zero fun _ hi => if_neg (by rw [mem_range] at hi; omega)
  rw [← ht.sum_add_tsum_nat_add (l-8),hz,zero_add]
  simp_rw [he]
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_right _ (weight_tsum_pos (neg_neg_of_pos hs)).le
  rw [weight_neg,weight_neg,← div_eq_mul_inv,le_div_iff₀ (weight_pos _ _),
    inv_mul_le_iff₀ (weight_pos _ _),← weight_level_add]
  exact weight_level_mono hs.le (by omega)

theorem algebra_rule {s : ℝ} (hs : 0 < s) : ∃ C, ProductRule s s C := by
  let W := dyadicWeight (-s)
  let D := ∑' i, W i
  have hW : Summable W := weight_summable (neg_neg_of_pos hs)
  have hD : 0 < D := weight_tsum_pos (neg_neg_of_pos hs)
  have h8 := weight_pos s 8
  refine ⟨2*dyadicWeight s 8*D^2,⟨by positivity,?_⟩⟩
  intro l
  let G := highWeight s l
  have hw : 0 ≤ W := fun i => (weight_pos _ _).le
  have hg : 0 ≤ G := highWeight_nonneg _ _
  obtain ⟨hG,hb⟩ := highWeight_sum hs l
  have h1 := hG.mul_of_nonneg hW hg hw
  have h2 := hW.mul_of_nonneg hG hw hg
  refine ⟨fun p => G p.1 * W p.2 + W p.1 * G p.2,
    fun p => add_nonneg (mul_nonneg (hg _) (hw _)) (mul_nonneg (hw _) (hg _)),
    h1.add h2,?_,?_⟩
  · rw [h1.tsum_add h2,← hG.tsum_mul_tsum hW h1,← hW.tsum_mul_tsum hG h2]
    change (∑' i, G i)*D + D*(∑' i, G i) ≤ _
    have ht : (∑' i, G i) ≤ dyadicWeight s 8 * dyadicWeight (-s) l * D := hb
    apply (add_le_add (mul_le_mul_of_nonneg_right ht hD.le)
      (mul_le_mul_of_nonneg_left ht hD.le)).trans
    exact le_of_eq (by ring)
  · intro i j h
    change W i*W j ≤ G i*W j + W i*G j
    rcases le_total i j with hle|hle
    · have he : G j = W j := if_pos (h.2.trans_eq (by rw [max_eq_right hle]))
      exact le_add_of_nonneg_of_le (mul_nonneg (hg _) (hw _)) (by rw [he])
    · have he : G i = W i := if_pos (h.2.trans_eq (by rw [max_eq_left hle]))
      exact le_add_of_le_of_nonneg (by rw [he]) (mul_nonneg (hw _) (hg _))

end Kawasaki
