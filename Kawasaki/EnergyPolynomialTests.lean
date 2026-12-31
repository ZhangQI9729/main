import Kawasaki.EnergyThreeFactors

/-! Dual and ordinary terms in tests of the Wick cubic difference. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open Finset
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {e u v z w f g x y : Grid N → ℝ}
  {M ν A χ T C D B K L t s : ℝ}
open Auxiliary (cx)

theorem dot_norm (f g : Grid N → ℝ) : |dot f g| ≤ two f * two g := by
  have he : |dot f g| ≤ gridL1 (cx f * cx g) := by
    rw [dot,gridPair,abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans_eq ?_) (sq_nonneg _)
    simp [cx,abs_mul]
  exact he.trans (gridL1_mul _ _)

theorem mixed_sq (f g : Grid N → ℝ) :
    two (f*g) ≤ two (f*f) + two (g*g) := by
  have he : two (f*g)^2 ≤ two (f*f)^2 + two (g*g)^2 := by
    rw [two_sq,two_sq,two_sq,dot,dot,dot,gridPair,gridPair,gridPair,
      ← mul_add,← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (sq_nonneg _)
    simp only [Pi.mul_apply]
    nlinarith [sq_nonneg (f j*f j-g j*g j),sq_nonneg (f j*g j)]
  apply le_of_sq_le_sq _ (add_nonneg (two_nonneg _) (two_nonneg _))
  nlinarith [mul_nonneg (two_nonneg (f*f)) (two_nonneg (g*g))]

structure TestBound (ρ : Plane → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  ordinary : fourthCost ≤ C
  twoH : ∀ (N : ℕ), 16 ≤ N → ∀ f g z : Grid N → ℝ,
    |dot (f*g) z| ≤ C * size ρ z * one f * one g
  threeH : ∀ (N : ℕ), 16 ≤ N → ∀ f g w z : Grid N → ℝ,
    |dot (f*g*w) z| ≤ C * size ρ z * one f * one g * one w

theorem test_bound (H : Cutoff ρ) : ∃ C, TestBound ρ C := by
  obtain ⟨U,hu,ht⟩ := H.grid_triple zero_lt_one le_rfl (by norm_num : (1:ℝ)/8 < 1)
  obtain ⟨V,hv,hd⟩ := H.grid_duality zero_lt_one (by norm_num : (1:ℝ)/8 < 1)
  have hf := fourth_nn
  refine ⟨U+7*V*fourthCost+fourthCost,by positivity,by nlinarith,?_,?_⟩
  · intro N hN f g z
    rw [dot_eq,cx_mul]
    apply (ht _ hN _ _ _).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by nlinarith : U ≤ U+7*V*fourthCost+fourthCost) (size_nonneg ρ z))
      (one_nonneg f)) (one_nonneg g)
  intro N hN f g w z
  rw [dot_eq,cx_mul,cx_mul]
  have hz := size_nonneg ρ z
  apply (hd _ hN _ _).trans
  apply (mul_le_mul_of_nonneg_left (three_modulus _ _ _) (show 0 ≤ V * size ρ z by positivity)).trans
  have hk' : 7*V*fourthCost ≤ U+7*V*fourthCost+fourthCost := by linarith
  exact (le_of_eq (by unfold size one; ring)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk' hz) (one_nonneg f)) (one_nonneg g)) (one_nonneg w))

end Kawasaki.Energy

