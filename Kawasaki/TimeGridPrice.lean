import Kawasaki.TimeGridSeries

/-! At a fine scale the number of new grid points is offset by the time regularity. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.TimeGrid
variable {T : ℝ} {K j n i p : ℕ} {E : Type} [NormedAddCommGroup E]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → C(Window T,E)}
    {hT : 0 < T} {A B : ℝ}

theorem refinement_price (hK : 0 < K) (hp : 3 ≤ p) (hT : 0 < T) (hB : 0 ≤ B)
    (j : ℕ) :
    ((count K (j+1) : ℝ) + 1)*(((2:ℝ)^j)^(2*p)*(B*(T/(count K j))^p)) ≤
      32*K*B*(T/K)^p * ((2:ℝ)⁻¹)^j := by
  have hc : (count K (j+1) : ℝ) + 1 ≤ 32*(K:ℝ)*16^j := by
    have h1 : 1 ≤ (count K (j+1) : ℝ) := by exact_mod_cast count_pos hK (j+1)
    rw [succ,count] at h1 ⊢
    push_cast at h1 ⊢
    linarith
  have hh : (16:ℝ)*(4⁻¹)^p ≤ 2⁻¹ := by
    have hl := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 4⁻¹) (by norm_num) hp
    norm_num at hl
    linarith
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh j)
    (by positivity : 0 ≤ 32*K*B*(T/K)^p))
  apply le_of_eq
  rw [count,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_mul_eq_div_div,
    pow_mul ((2:ℝ)^j),← pow_mul (2:ℝ) j 2,Nat.mul_comm j 2,pow_mul (2:ℝ) 2 j,
    show (2:ℝ)^2 = 4 by norm_num,div_pow (T/K),mul_pow (16:ℝ),
    ← pow_mul (4:ℝ)⁻¹,Nat.mul_comm p j,pow_mul,inv_pow,inv_pow]
  rw [show (16:ℝ) = 4^2 by norm_num,← pow_mul (4:ℝ) 2 j,Nat.mul_comm 2 j,
    pow_mul (4:ℝ) j 2,← pow_mul ((4:ℝ)^j) 2 p,Nat.mul_comm 2 p,
    pow_mul ((4:ℝ)^j) p 2]
  field_simp

end Kawasaki.TimeGrid

