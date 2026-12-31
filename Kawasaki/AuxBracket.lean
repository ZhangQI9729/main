import Kawasaki.PairVariance

/-! Pointwise jump and carré-du-champ estimates in Lemma l:rate. -/
open Real Finset
noncomputable section
namespace Kawasaki
variable {I : Type*} [Fintype I] [DecidableEq I] (σ : Config I) (u : I → ℝ)

def spinLinear (τ : Config I) := ∑ i, spin τ i * u i

theorem spin_jump_bound {B : ℝ} (hu : ∀ z, |u z| ≤ B) (x y : I) :
    |spinLinear u (exch x y σ) - spinLinear u σ| ≤ 4*B := by
  unfold spinLinear
  rw [exchange_linear,abs_mul]
  apply (mul_le_mul (spin_diff_le _ _ _) ((abs_sub _ _).trans (add_le_add (hu y) (hu x)))
    (abs_nonneg _) (by norm_num)).trans
  exact le_of_eq (by ring)

namespace Kac
variable [Nonempty I] (k : Kac I) (β Q : ℝ)

def auxBracket (τ : Config I) (v : I → ℝ) :=
  4*Q*∑ x, ∑ y, k.auxRate β τ x y*(v x-v y)^2

theorem auxBracket_eq :
    k.auxGenerator β Q (fun τ => spinLinear u τ ^ 2) σ -
    2 * spinLinear u σ * k.auxGenerator β Q (spinLinear u) σ = k.auxBracket β Q σ u := by
  have h (x y : I) :
      k.auxRate β σ x y * (spinLinear u (exch x y σ)^2 - spinLinear u σ ^ 2) -
      2 * spinLinear u σ * (k.auxRate β σ x y * (spinLinear u (exch x y σ)-spinLinear u σ)) =
      4 * (k.auxRate β σ x y * (u x-u y)^2) := by
    by_cases ha : σ x = true ∧ σ y = false
    · have he : spinLinear u (exch x y σ) - spinLinear u σ = 2*(u y-u x) := by
        rw [spinLinear,spinLinear,exchange_linear,show spin σ x = 1 by simp [spin,ha.1],
          show spin σ y = -1 by simp [spin,ha.2]]
        ring
      rw [sub_eq_iff_eq_add.mp he]
      ring
    · simp [k.auxRate_zero β σ x y ha]
  have ht := sum_congr (s₁ := univ) rfl (fun x _ =>
    sum_congr (s₁ := univ) rfl fun y _ => h x y)
  simp only [sum_sub_distrib,← mul_sum] at ht
  unfold auxGenerator auxBracket
  linear_combination Q*ht

theorem auxBracket_le (hQ : 0 ≤ Q) (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) :
    k.auxBracket β Q σ u ≤ (8/auxFloor)*Q*(∑ z, centerVec u z ^ 2) := by
  have H (x y : I) := mul_le_mul_of_nonneg_right (k.auxRate_bound β σ x y hβ hσ)
    (sq_nonneg (u x - u y))
  have hs := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ) (fun y _ => H x y))
  simp only [← mul_sum,pair_sq u] at hs
  apply (mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*Q by positivity)).trans
  have hd := auxFloor_pos
  have hn : (0:ℝ) < Fintype.card I := by positivity
  exact le_of_eq (by field_simp; ring)

theorem auxBracket_comp (hQ : 0 ≤ Q) {E : ℝ} (hE : 0 ≤ E)
    (he : ∀ x y, σ x = true → σ y = false →
      |Fintype.card I * k.auxRate β σ x y - 1| ≤ E)
    (hu : ∑ x, u x = 0) :
    |k.auxBracket β Q σ u - 4*Q/Fintype.card I * (∑ x, ∑ y, allowedPair σ x y*(u x-u y)^2)| ≤
      8*Q*E*(∑ x, u x^2) := by
  have hn : (0:ℝ) < Fintype.card I := by positivity
  have H (x y : I) :
      |Fintype.card I * k.auxRate β σ x y - allowedPair σ x y| ≤ E := by
    by_cases ha : σ x = true ∧ σ y = false
    · rw [allowedPair,if_pos ha]; exact he _ _ ha.1 ha.2
    · rw [k.auxRate_zero β σ x y ha,allowedPair,if_neg ha,mul_zero,sub_zero,abs_zero]
      exact hE
  have hs :
      |(∑ x, ∑ y, (Fintype.card I*k.auxRate β σ x y - allowedPair σ x y)*(u x-u y)^2)| ≤
        E*(2*Fintype.card I*(∑ x, u x^2)) := by
    rw [← pair_sq_zero_mean _ hu,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum; intro x _
    rw [mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum; intro y _
    rw [abs_mul,abs_of_nonneg (sq_nonneg (u x-u y))]
    exact mul_le_mul_of_nonneg_right (H x y) (sq_nonneg _)
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum] at hs
  have ht := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*Q / Fintype.card I by positivity)
  rw [← abs_of_nonneg (show 0 ≤ 4*Q / Fintype.card I by positivity),← abs_mul,
    abs_of_nonneg (show 0 ≤ 4*Q / Fintype.card I by positivity)] at ht
  unfold auxBracket
  convert ht using 1
  · congr 1
    field_simp
  · field_simp
    ring

end Kac
end Kawasaki
