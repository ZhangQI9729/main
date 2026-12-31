import Kawasaki.WaveOrthogonality

/-! Bounds in terms of the exact Fourier support and the absolute
sum of the Kac symbol. No factor proportional to the lattice volume
is lost in the variation bound. -/
open Finset Real
noncomputable section
namespace Kawasaki.Kac
open JumpSystem
variable {N : ℕ} {a d b A : ℝ} {s : Finset Frequency} {z : Spectrum}
    (K : Kac (Grid N)) (β : ℝ) (ha : 0 < a)

theorem test_bracket_le (d b : ℝ) (s : Finset Frequency) (z : Spectrum) (σ : Config (Grid N)) :
    (K.gridHeat β ha b).bracket (K.observable d b s z) (K.observable d b s z) σ ≤
    4/(a*d^2) * K.smoothedPair s s z z := by
  have he := mesh_pos N
  let ε := mesh N
  let α := accel a b ε
  let δ := amplitude d b ε
  have hc : ε^6 / (α*δ^2) = 1/(a*d^2)*ε^2 := by
    rw [← noise_balance he a d b]
    change ε^6 / (α*δ^2) = ε^6 * (ε^2)⁻¹ / (α*δ^2) * ε^2
    have he' : ε ≠ 0 := he.ne'
    simp only [div_eq_mul_inv]
    field_simp
  have hg := K.fieldTest_bracket (axes N) β α ε δ he.ne' (gridPoly N s z) (gridPoly N s z) σ
  dsimp only at hg
  rw [gridHeat,bracket_eq,heatSystem_L,heatSystem_L,Pi.sub_apply,Pi.sub_apply,Pi.mul_apply]
  refine hg.le.trans ?_
  rw [hc,smoothedPair,grid_sbp,sum_comm]
  rw [show 4/(a*d^2) = 1/(a*d^2)*4 by ring,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [gridPair, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_assoc _ (grad _ _ _ _)]
  apply mul_le_mul_of_nonneg_right _ (mul_self_nonneg _)
  apply (mul_le_of_le_one_left (sq_nonneg _) (K.rate_bounds β _ _ σ).2.le).trans
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (spin_diff_le _ _ _) 2).trans_eq (by norm_num)

variable (hk : K.TranslationInvariant) (hs : s ⊆ freqBox N) (hz : ∀ k ∈ s, ‖z k‖ ≤ 1)
include hk hs hz

theorem poly_symbol_sup (x : Grid N) :
    |K.apply (gridPoly N s z) x| ≤ ∑ i, |K.symbol i| := by
  unfold gridPoly
  rw [apply_sum,sum_index N (fun k => |K.symbol k|)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _))
  refine sum_le_sum fun k h => ?_
  rw [K.apply_wave hk,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((wave_abs _ _ _).trans (hz k h))

theorem poly_jump (hd : 0 < d) (hA : ∑ i, |K.symbol i| ≤ A*fluctScale d b (mesh N))
    (σ : Config (Grid N)) (x y : Grid N) :
    |K.observable d b s z (exch x y σ) - K.observable d b s z σ| ≤
      4*A*amplitude d b (mesh N) := by
  have he := mesh_pos N
  have hδ : 0 < amplitude d b (mesh N) := by unfold amplitude; positivity
  have ht (x : Grid N) := (K.poly_symbol_sup hk hs hz x).trans hA
  rw [observable,fieldTest_incr,abs_mul,abs_mul,abs_of_pos
    (show 0 < mesh N^2 / amplitude d b (mesh N) by positivity)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (spin_diff_le σ x y) (by positivity))
    ((abs_sub _ _).trans (add_le_add (ht y) (ht x))) (abs_nonneg _) (by positivity)).trans_eq
      (by unfold fluctScale; field_simp; ring)

end Kawasaki.Kac
