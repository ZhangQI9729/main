import Kawasaki.RegularPowers
import Kawasaki.GridProductDual

/-! Exact grid duality for the negative Sobolev norm in e:forcing5.
The testing vector is the Fourier multiplier applied to the product
on the same grid, including all aliases. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
open Refresh (hat hat_zero hat_add hat_scale hat_inv hat_sq hat_apply)
open scoped ComplexConjugate

def sobTest (s : ℝ) (f : Grid N → ℝ) :=
  gridOp (fun k => (1+omega k)^(-s)) (cx f)

theorem sob_test_pair (s : ℝ) (f : Grid N → ℝ) :
    gridDual (sobTest s f) (cx f) = (gridHSq (-s) (cx f):ℂ) := by
  rw [gridDual_dft,sum_index,gridHSq,Complex.ofReal_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [sobTest,gridOp_dft,centered_index (mem_freqBox.mp hk),
    show dft (cx f) (-(index N k)) = _ from dft_conj f _,mul_assoc]
  change _ * (dft (cx f) _ * conj (dft (cx f) _)) = _
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul]

theorem sob_test_energy (s : ℝ) (f : Grid N → ℝ) :
    gridHSq s (sobTest s f) = gridHSq (-s) (cx f) := by
  rw [gridHSq,gridHSq]
  refine sum_congr rfl fun k hk => ?_
  have ho := omega_weight_pos k
  rw [sobTest,gridOp_dft,centered_index (mem_freqBox.mp hk),norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_assoc,sq,← mul_assoc,
    ← Real.rpow_add ho,add_neg_cancel,Real.rpow_zero,one_mul]

theorem sob_product (H : Cutoff ρ) (hs : 0 < s) (hs' : s ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 16 ≤ N → ∀ f z : Grid N → ℝ,
      gridHSq (-s) (cx (f*z)) ≤ A*gn ρ (-(s/2)) z^2 * gridHSq s (cx f) := by
  obtain ⟨A,hA,he⟩ := H.grid_triple hs hs' (half_lt_self hs)
  refine ⟨A^2,by positivity,fun N hN f z => ?_⟩
  let X := gridHSq (-s) (cx (f*z))
  have hx : 0 ≤ X := gridHSq_nonneg _ _
  have hf := gridHSq_nonneg s (cx f)
  have ht := he N hN (cx f) (sobTest s (f*z)) (cx z)
  have hu : gridDual (cx f*sobTest s (f*z)) (cx z) =
      gridDual (sobTest s (f*z)) (cx (f*z)) := by
    rw [gridDual,gridDual,show cx (f*z) = cx f*cx z from by funext i; simp [cx],mul_left_comm]
    rw [mul_assoc]
  rw [hu,sob_test_pair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx,sob_test_energy] at ht
  have hy := pow_le_pow_left₀ hx ht 2
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hf] at hy
  rcases hx.eq_or_lt with h|h
  · rw [← show 0 = gridHSq (-s) (cx (f*z)) from h]; positivity
  apply le_of_mul_le_mul_right _ h
  rw [← sq]
  exact hy

end Kawasaki.Auxiliary
