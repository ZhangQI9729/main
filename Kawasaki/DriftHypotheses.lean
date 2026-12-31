import Kawasaki.Renormalization

/-! Interface between the estimates of §§2–5 and the drift and bracket of §6.
Every hypothesis stated here is a bound on the lattice data or a scalar, not
a convergence assertion about the generator. -/
open Real Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki
open Kac

structure LatticeEstimates (size : ℕ → ℕ) (K : ∀ n, Kac (Grid (size n)))
    (β q : ℕ → ℝ) (m : ℕ → ℤ) (p : ∀ n, Grid (size n) → ℝ)
    (W : ∀ n, Config (Grid (size n)) → ℝ) (a d g b ζ c D M : ℝ) (r : ℕ) : Prop where
  diverges : Tendsto size atTop atTop
  a_pos : 0 < a
  d_pos : 0 < d
  g_pos : 0 < g
  b_lo : 1/2 ≤ b
  b_hi : b < 1
  loss_pos : 0 < ζ
  loss : ζ < (7*b-3)/8
  kernel_constant : 0 ≤ c
  annulus_constant : 0 ≤ D
  moment_constant : 1 ≤ M
  moment_order : 8 ≤ ζ/2*r
  estimates : ∀ᶠ n in atTop,
    (∀ i, CurrentInputs (K n) (β n) (m n) (p n) (axes (size n) i) g b ζ c D M r (W n)) ∧
    (K n).TranslationInvariant ∧ (∀ x i, (K n).K x (x+axes (size n) i) = q n)

namespace LatticeEstimates
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β q : ℕ → ℝ} {m : ℕ → ℤ} {p : ∀ n, Grid (size n) → ℝ}
  {W : ∀ n, Config (Grid (size n)) → ℝ} {a d g b ζ c D M : ℝ} {r : ℕ}
  (h : LatticeEstimates size K β q m p W a d g b ζ c D M r)
include h

theorem mesh_limit : Tendsto (fun n => mesh (size n)) atTop (𝓝 0) :=
  mesh_tendsto.comp h.diverges

theorem contact_bound : ∀ᶠ n in atTop, |q n| ≤ (c * g^2) * mesh (size n) := by
  filter_upwards [h.estimates] with n hn
  have he := mesh_pos (size n)
  rw [← hn.2.2 0 0, abs_of_nonneg ((K n).nonneg _ _)]
  apply ((hn.1 0).kac _ _).trans
  rw [rangeParam, mul_pow, ← mul_assoc, ← Real.rpow_mul_natCast he.le]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg h.kernel_constant (sq_nonneg _))
  have hb := h.b_lo
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge he (mesh_le_one _)
    (by push_cast; linarith : 1 ≤ b*(↑(2:ℕ):ℝ))

theorem expansion (s : Finset Frequency) (z : Frequency → ℂ) :
    Tendsto (fun n => (K n).resNorm (β n) (m n) (bonds (axes (size n)))
      (accel a b (mesh (size n))) (driftError (K n) (β n) (q n) a d b
        (gridPoly (size n) s z))) atTop (𝓝 0) := by
  obtain ⟨L,hL,ht⟩ := test_bounds s z
  refine drift_expansion (K := K) (P := p) (Y := W) size h.diverges h.a_pos h.d_pos
    h.g_pos h.b_lo h.b_hi h.loss_pos h.loss h.kernel_constant h.annulus_constant
    h.moment_constant h.moment_order hL ?_
  filter_upwards [h.estimates] with n hn
  exact ⟨hn.1, hn.2.1, hn.2.2, ht _⟩

theorem stable_waveH (i : Frequency) (z : ℂ) :
    ∀ᶠ n in atTop, rms ((K n).gibbs (β n) (m n))
      ((K n).waveH (amplitude d b (mesh (size n))) 0 i z) ≤
        ((g/d)^3 * ‖z‖ * M) * mesh (size n) ^ (-ζ) := by
  filter_upwards [h.estimates] with n hn
  have hi := hn.1 0
  let ε := mesh (size n)
  have he : 0 < ε := mesh_pos _
  have hd := h.d_pos
  have hg := h.g_pos
  have hδ : 0 < amplitude d b ε := by unfold amplitude; positivity
  have hW := rms_powers ((K n).gibbs_nonneg _ _) hi.thermal.one hi.moment (by decide : 3 ≤ 6)
  have hc : 0 ≤ (g/d)^3 * ‖z‖ := by positivity
  rw [mul_assoc _ M]
  refine (rms_dominate ((K n).gibbs_nonneg _ _) hc ?_).trans
    (mul_le_mul_of_nonneg_left hW hc)
  intro σ
  have hw := hi.thermal.W_nonneg σ
  have hx (x : Grid (size n)) :
      |(K n).rescaled (amplitude d b ε) σ x| ≤ g/d * W n σ := by
    rw [rescaled, abs_div, abs_of_pos hδ]
    apply (div_le_div_of_nonneg_right (hi.thermal.field σ x) hδ.le).trans
    unfold rangeParam amplitude
    change g * ε ^ b * W n σ / (d * ε ^ b) ≤ _
    exact le_of_eq (by field_simp)
  have hF (x : Grid (size n)) :
      |H 3 ((K n).rescaled (amplitude d b ε) σ x) 0 * wave (index _ i) z x| ≤
        (g/d)^3 * ‖z‖ * W n σ ^ 3 := by
    rw [H_three, mul_zero, zero_mul, sub_zero]
    exact (abs_prod_bound (abs_pow_bound (hx x) 3) (wave_abs _ _ _)).trans (le_of_eq (by ring))
  rw [waveH, gridPair, abs_mul, abs_of_nonneg (sq_nonneg (mesh _)),
    abs_of_nonneg (pow_nonneg hw 3)]
  apply (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s := univ) fun x _ => hF x)) (sq_nonneg _)).trans
  rw [sum_const, card_univ, nsmul_eq_mul, mesh_card, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 he.ne'), one_mul]

end LatticeEstimates
end Kawasaki

