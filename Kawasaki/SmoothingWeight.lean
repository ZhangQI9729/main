import Kawasaki.Fading

/-! The multiplier required for the positive Sobolev estimate in §4.
The diagonal deletion is included up to the edge of the Fourier box. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}
variable {B D r : ℝ}
variable {ρ : Plane → ℝ} {ψ φ : Frequency → ℝ} {J L n l : ℕ} {q : ℕ} {v₀ : Torus} {z₀ : ℂ}
variable {g b d : ℝ}

def Smoothing (K : Kac (Grid N)) (Q L : ℝ) :=
  ∀ i, InBox N i → i ≠ 0 →
    freqLen i^2 * |K.symbol (index N i)| ≤ L * K.auxDecay Q 1 i

theorem deleted_square (hγ : 0 < t) (hi : InBox N i) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hs : |K.symbol (index N i)| ≤ C/(1+mesh N/t*freqLen i)^2 + B*t^2) :
    |K.symbol (index N i)| * (mesh N/t*freqLen i)^2 ≤ C+B := by
  have hl := freqLen_nonneg i
  have hx := mesh_pos N
  have hp : 0 ≤ mesh N/t*freqLen i := by positivity
  apply (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans
  rw [add_mul]
  apply add_le_add
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (by linarith) _) hC
  · rw [show B*t^2*(mesh N/t*freqLen i)^2 = B*(mesh N*freqLen i)^2 by field_simp]
    exact mul_le_of_le_one_right hB (pow_le_one₀ (by positivity) (mesh_frequency_le hi))

theorem smoothing_weight (hg : 0 < g) (hd : 0 < d) (hc : 0 < c)
    (h : RateBounds K (fluctScale d b (mesh N)) 1 c B)
    (hs : ∀ i, InBox N i →
      |K.symbol (index N i)| * (physRange g b (mesh N)*freqLen i)^2 ≤ T) :
    Smoothing K (fluctScale d b (mesh N)) (max 1 (T*g^2/d^2) / c) := by
  intro i hi hn
  have hp : 0 < physRange g b (mesh N) := div_pos (mesh_pos _) (range_positive hg _ _)
  have ht : 0 < max 1 (T*g^2/d^2) := by positivity
  have hu := (h _ hi hn).1
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (div_pos ht hc).le)
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne',rateWeight,mul_min_of_nonneg _ _ ht.le]
  apply le_min
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((K.symbol_le _).trans (le_max_left _ _)) (sq_nonneg _)
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (fluct_pos hd _ _).le)
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    rw [mul_assoc _ (fluctScale _ _ _),fluct_range (mesh_pos N),
      show T*g^2/d^2*(d^2/g^2) = T by field_simp]
    have he := hs i hi
    rw [mul_pow] at he
    linarith

end Kawasaki.Auxiliary

namespace Kawasaki.RadialProfile
open Auxiliary
open scoped ContDiff
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {b d g R c B : ℝ} {F : Plane → ℝ}

theorem smoothing (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F) (hn : Tendsto size atTop atTop)
    (hg : 0 < g) (hd : 0 < d) (hb : 0 < b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
    (hc : 0 < c)
    (hr : ∀ᶠ n in atTop, RateBounds (K n) (fluctScale d b (mesh (size n))) 1 c B) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, Smoothing (K n) (fluctScale d b (mesh (size n))) L := by
  obtain ⟨D,hD,hs⟩ := h.decay hf (fun n => range_positive hg b (size n))
    (rangeParam_limit hn g hb) (size_range hn hg hb hb') hk 2
  refine ⟨max 1 ((D+2*F 0)*g^2/d^2) / c,by positivity,?_⟩
  filter_upwards [hr,hs] with n hr' hs'
  exact smoothing_weight hg hd hc hr' (fun i hi =>
    deleted_square (range_positive hg b (size n)) hi hD.le
      (mul_nonneg (by norm_num) (h.nonneg 0)) (hs' i hi))

end Kawasaki.RadialProfile
