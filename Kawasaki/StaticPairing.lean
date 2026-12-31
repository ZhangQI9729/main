import Kawasaki.StaticBounds

/-! Consequences of e:prep0 on a fixed finite test support. -/
open Finset Filter Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} {h : Cutoff ρ} {size : ℕ → ℕ}
    {K : ∀ n, Kac (Grid (size n))} {β : ℕ → ℝ} {m : ℕ → ℤ}
    {f : ∀ n, Config (Grid (size n)) → Grid (size n) → ℝ}

theorem pairingCost_ge (s : ℝ) {S : Finset Frequency} {k : Frequency} (hk : k ∈ S)
    (z : Spectrum) : ‖z k‖ * coefficientCost s (-k) ≤ pairingCost s S z :=
  single_le_sum (f := fun i => ‖z i‖ * coefficientCost s (-i))
    (fun _ _ => mul_nonneg (norm_nonneg _) (coefficientCost_nonneg _ _)) hk

theorem extendedMoments.waves (hn : Tendsto size atTop atTop)
    (hm : extendedMoments h size K β m f) (S : Finset Frequency) (z : Spectrum) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ n in atTop, ∀ i ∈ S, rms ((K n).gibbs (β n) (m n))
      (fun σ => gridPair (mesh (size n)) (f n σ) (wave (index (size n) i) (z i))) ≤ T := by
  obtain ⟨C,hC,hh⟩ := hm 1 zero_lt_one 2
  have hc := pairingCost_nonneg (-1) S z
  refine ⟨pairingCost (-1) S z * √C, by positivity, ?_⟩
  filter_upwards [hh,box_eventually hn S] with n hb hs
  let F (σ) := ‖extendField h (-1) (f n σ)‖
  have ht : rms ((K n).gibbs (β n) (m n)) F ≤ √C := Real.sqrt_le_sqrt hb
  intro i hi
  apply le_trans _ (mul_le_mul_of_nonneg_left ht hc)
  apply rms_dominate ((K n).gibbs_nonneg _ _) hc
  intro σ
  rw [abs_of_nonneg (show 0 ≤ F σ from norm_nonneg _)]
  exact (pair_wave_le h (-1) (f n σ) (hs i hi) _).trans
    (mul_le_mul_of_nonneg_right (pairingCost_ge _ hi z) (norm_nonneg _))

/-- ε–J formulation of the double-limit moment hypothesis, p=1. -/
def extensionApproximation (H : Cutoff ρ) (size : ℕ → ℕ)
    (K : ∀ n, Kac (Grid (size n))) (β : ℕ → ℝ) (m : ℕ → ℤ)
    (err : ∀ _J n : ℕ, Config (Grid (size n)) → Grid (size n) → ℝ) :=
  ∀ η : ℝ, 0 < η → ∀ᶠ J in atTop, ∀ᶠ n in atTop,
    ∑ σ, (K n).gibbs (β n) (m n) σ * ‖extendField H (-1) (err J n σ)‖ < η

theorem extensionApproximation.pair {err : ∀ _J n : ℕ, Config (Grid (size n)) → Grid (size n) → ℝ}
    (hn : Tendsto size atTop atTop) (he : extensionApproximation h size K β m err)
    (S : Finset Frequency) (z : Spectrum) :
    ∀ η : ℝ, 0 < η → ∀ᶠ J in atTop, ∀ᶠ n in atTop,
      ∑ σ, (K n).gibbs (β n) (m n) σ *
        |gridPair (mesh (size n)) (err J n σ) (gridPoly (size n) S z)| < η := by
  intro η hη
  let C := pairingCost (-1) S z
  have hc : 0 ≤ C := pairingCost_nonneg _ _ _
  filter_upwards [he (η/(C+1)) (by positivity)] with J hJ
  filter_upwards [hJ,box_eventually hn S] with n hn' hs
  have ht := (lt_div_iff₀' (by positivity : 0 < C+1)).mp hn'
  rw [mul_sum] at ht
  refine lt_of_le_of_lt (sum_le_sum fun σ _ => ?_) ht
  rw [mul_left_comm (C+1)]
  exact mul_le_mul_of_nonneg_left ((pair_poly_le h (-1) _ hs z).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
      ((K n).gibbs_nonneg _ _ _)

end Kawasaki
