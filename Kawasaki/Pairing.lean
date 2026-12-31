import Kawasaki.LittleGrid

/-! §2. Pairing the grid with a fixed trigonometric polynomial costs a
constant independent of the mesh. No spatial regularity loss is needed. -/
open Finset Filter Real
open scoped ComplexConjugate Topology
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} (h : Cutoff ρ) (s : ℝ) {N : ℕ}

theorem pair_wave (f : Grid N → ℝ) (k : Grid N) (z : ℂ) :
    gridPair (mesh N) f (wave k z) = (z * dft (fun x => (f x : ℂ)) (-k)).re := by
  have hc : (Fintype.card (Grid N) : ℂ) = ((mesh N ^ 2 : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, mesh_card, Complex.ofReal_inv]
  rw [dft, rawFT, hc, div_inv_eq_mul, ← mul_assoc, Complex.mul_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.ofReal_re, mul_comm _ (mesh N^2), gridPair,
    mul_sum _ _ z, Complex.re_sum]
  refine congrArg (fun r => mesh N^2 * r) (sum_congr rfl fun x _ => ?_)
  rw [mode_neg_left, starRingEnd_self_apply, mul_left_comm z, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

theorem box_eventually {size : ℕ → ℕ} (hn : Tendsto size atTop atTop) (S : Finset Frequency) :
    ∀ᶠ n in atTop, ∀ k ∈ S, -k ∈ freqBox (size n) := by
  rw [eventually_all_finset]
  intro k _
  filter_upwards [hn.eventually (eventually_ge_atTop (max k.1.natAbs k.2.natAbs))]
    with n hx
  simp only [mem_freqBox, InBox, Prod.fst_neg, Prod.snd_neg, Int.natAbs_neg]
  exact max_le_iff.mp hx

theorem pair_wave_le (f : Grid N → ℝ) {k : Frequency} (hk : -k ∈ freqBox N) (z : ℂ) :
    |gridPair (mesh N) f (wave (index N k) z)| ≤
      ‖z‖ * coefficientCost s (-k) * ‖extendField h s f‖ := by
  rw [pair_wave, ← index_neg, mul_assoc]
  apply (Complex.abs_re_le_norm _).trans
  have he := extendField_coeff h s f (-k)
  rw [if_pos hk] at he
  rw [norm_mul, ← he]
  exact mul_le_mul_of_nonneg_left (coeff_norm h s _ _) (norm_nonneg _)

def pairingCost (s : ℝ) (S : Finset Frequency) (z : Spectrum) :=
  ∑ k ∈ S, ‖z k‖ * coefficientCost s (-k)

theorem pairingCost_nonneg (S : Finset Frequency) (z : Spectrum) : 0 ≤ pairingCost s S z :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (coefficientCost_nonneg _ _)

theorem pair_poly_le (f : Grid N → ℝ) {S : Finset Frequency}
    (hs : ∀ k ∈ S, -k ∈ freqBox N) (z : Spectrum) :
    |gridPair (mesh N) f (gridPoly N S z)| ≤ pairingCost s S z * ‖extendField h s f‖ := by
  unfold gridPoly gridPair
  simp only [mul_sum]
  rw [sum_comm, pairingCost, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun k hk => ?_
  rw [← mul_sum]
  exact pair_wave_le h s f (hs k hk) (z k)

end Kawasaki
