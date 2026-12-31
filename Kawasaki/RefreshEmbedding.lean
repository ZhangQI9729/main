import Kawasaki.RefreshBesov
import Kawasaki.StaticLimit

/-! Deterministic transfer of the sup-norm comparison to the norm of
the trigonometric extension. The constant is independent of the grid. -/
open Real Finset
open scoped ComplexConjugate
noncomputable section
namespace Kawasaki.Refresh
variable {N : ℕ} {K : Kac (Grid N)} {M β t r l L A V Q R δ : ℝ}
    {f g z y : Grid N → ℝ} {σ τ : Config (Grid N)} {i : Frequency}
variable {u : Spectrum} {m : ℤ} {n : ℕ}
variable {ρ : Plane → ℝ} {c : ℂ} {j p J : ℕ} {s : ℝ}

def Embeds (H : Cutoff ρ) (s A : ℝ) :=
  ∀ N : ℕ, 16 ≤ N → ∀ f : Grid N → ℝ, ∀ R : ℝ, 0 ≤ R →
    (∀ i, |f i| ≤ R) → ‖extendField H (-s) f‖ ≤ A * R

theorem embeds (H : Cutoff ρ) (hs : 0 < s) : ∃ A, 0 < A ∧ Embeds H s A := by
  obtain ⟨a,ha,he⟩ := H.grid_interpolate 0 hs
  obtain ⟨b,hb,hb'⟩ := H.block_moment (le_refl (0:ℝ))
  refine ⟨a*b,by positivity,fun N hN f R hR hf => ?_⟩
  let g := fun i => (f i:ℂ)
  have hh : gridNorm ρ 0 g ≤ b * R := by
    apply gridNorm_le.mpr
    intro j hj
    have ht := (hb' N hN).2 j hj
    simp only [dyadicWeight,rpow_zero,one_pow,_root_.one_mul] at ht ⊢
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hb.le hR)).mpr
    apply gridOp_Linfty ht hR
    intro i
    simpa only [g,Complex.norm_real,Real.norm_eq_abs] using hf i
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh ha.le)
  apply (little_norm_le H _ (mul_nonneg ha.le (gridNorm_nonneg _ _ _))).mpr
  rw [extendField,coeff_finite H _ (extension_covers _)]
  have hh' := he N hN g
  rw [zero_sub] at hh'
  exact hh'

theorem Embeds.comparison {H : Cutoff ρ} (h : Embeds H s A)
    (hN : 16 ≤ N) (ha : 0 < A) (hM : |spinMean σ / δ| ≤ M)
    (ht : ∀ x, |K.field σ x / δ - z x / δ| ≤ 2 + |spinMean σ / δ|) (p : ℕ) :
    ‖extendField H (-s) (fun x => K.field σ x / δ)‖^p ≤
      2^p*((A*(2+M))^p + ‖extendField H (-s) (fun x => z x/δ)‖^p) := by
  have hm := (abs_nonneg _).trans hM
  let f := fun x => K.field σ x / δ
  let g := fun x => z x / δ
  have he : ‖extendField H (-s) (f-g)‖ ≤ A*(2+M) :=
    h N hN _ _ (by positivity) fun x => (ht x).trans (by linarith)
  rw [extendField_sub] at he
  apply le_trans _ (sum_power (by positivity : 0 ≤ A*(2+M)) (norm_nonneg _) p)
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_le_norm_sub_add (extendField H (-s) f) (extendField H (-s) g)).trans
    (add_le_add he le_rfl)

end Kawasaki.Refresh
