import Kawasaki.FiniteMoments
import Kawasaki.Annular
import Kawasaki.Resolvent

/-! Quantitative form of the integration-by-parts step in l:ibp. -/
open Finset Real
noncomputable section
namespace Kawasaki
variable {A : Type*} [Fintype A]

theorem rms_quotient {w b f : A → ℝ} {c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) (hb : ∀ i, c ≤ b i) :
    rms w (fun i => f i / b i) ≤ c⁻¹ * rms w f := by
  apply rms_dominate hw (inv_nonneg.mpr hc.le)
  intro i
  rw [abs_div, abs_of_pos (hc.trans_le (hb i)), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le hc (hb i)) (abs_nonneg _)

theorem rms_quotient_diff {w b f : A → ℝ} {c P : ℝ} (s : A → A)
    (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) (hb : ∀ i, c ≤ b i) (hp : 0 ≤ P)
    (hv : ∀ i, |b (s i) - b i| ≤ P) :
    rms w (fun i => f i / b i - f (s i) / b (s i)) ≤
      c⁻¹ * rms w (fun i => f i - f (s i)) + (c⁻¹ ^ 2 * P) * rms w f := by
  apply rms_two_terms hw (by positivity) (by positivity)
  intro i
  rw [abs_sub_comm]
  refine (quotient_change _ _ _ _ (hc.trans_le (hb _)) (hc.trans_le (hb _))).trans ?_
  rw [abs_sub_comm (b i), abs_sub_comm (f (s i)), abs_div, abs_of_pos (hc.trans_le (hb i))]
  have h1 := div_le_div_of_nonneg_left (abs_nonneg (f i)) hc (hb i)
  have h2 := mul_le_mul h1 (hv i) (abs_nonneg _) (by positivity)
  exact (div_le_div₀ (by positivity) (add_le_add_right h2 _) hc (hb (s i))).trans
    (le_of_eq (by ring))

/-- The factor E comes from the fourth root of the exceptional mass. -/
theorem split_product {w v f g : A → ℝ} {S E c : ℝ} {b : A → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hvw : ∀ i, v i ≤ w i)
    (hs : 0 ≤ S) (he : 0 ≤ E) (hc : 0 < c) (hb : ∀ i, c ≤ b i)
    (hf : rms w f ≤ S) (hf4 : rms w (fun i => f i ^ 2) ≤ S^2)
    (hm : ∑ i, (w i - v i) ≤ E^4) :
    ∑ i, w i * |f i / b i| * |g i| ≤
      c⁻¹ * S * rms v g + (c⁻¹ * (S*E)) * rms w g := by
  let u (i : A) := w i - v i
  have hu (i) : 0 ≤ u i := sub_nonneg.mpr (hvw i)
  have huw (i) : u i ≤ w i := sub_le_self _ (hv _)
  have hvf := (rms_quotient (f := f) hv hc hb).trans
    (mul_le_mul_of_nonneg_left ((rms_weight hvw _).trans hf) (by positivity))
  have huf := (rms_quotient (f := f) hu hc hb).trans (mul_le_mul_of_nonneg_left
    (rms_restrict hu huw hs he hf4 hm) (by positivity))
  refine le_trans ?_ (add_le_add
    ((abs_product hv _ g).trans (mul_le_mul_of_nonneg_right hvf (rms_nonneg _ _)))
    ((abs_product hu _ g).trans (mul_le_mul huf (rms_weight huw g)
      (rms_nonneg _ _) (by positivity))))
  rw [← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun _ _ => by unfold u; ring)

namespace Kac
variable {I : Type*} [Fintype I] [DecidableEq I] (k : Kac I) (β : ℝ) (m : ℤ)

theorem swap_L2 {β₀ : ℝ} (hβ : |β| ≤ β₀) (x y : I) (g : Config I → ℝ) :
    rms (k.gibbs β m) (fun σ => g (exch x y σ)) ≤
      exp (2 * β₀) * rms (k.gibbs β m) g := by
  have hw := k.gibbs_nonneg β m
  apply rms_le (mul_nonneg (exp_pos _).le (rms_nonneg _ _))
  rw [mul_pow, rms_sq hw, sq, ← exp_add, ← Equiv.sum_comp (swapCfg x y)
    (fun σ => k.gibbs β m σ * g σ ^ 2), mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (k.gibbs_change β m (mag_exch x y σ) (k.energy_exch_bound x y σ)).trans ?_
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (hw _)

theorem exchange_estimate {x y : I} (hxy : k.K x y = 0)
    {g F b : Config I → ℝ} {H S D c P E R : ℝ}
    (hs : 0 ≤ S) (hd : 0 ≤ D) (he : 0 ≤ E) (hc : 0 < c) (hp : 0 ≤ P)
    (hb : ∀ σ, c ≤ b σ) (hv : ∀ σ, |b (exch x y σ) - b σ| ≤ P)
    (hg : rms (k.gibbs β m) g ≤ 1)
    (hgs : rms (k.gibbs β m) (fun σ => g (exch x y σ)) ≤ R)
    (hf : rms (k.gibbs β m) F ≤ S)
    (hf4 : rms (k.gibbs β m) (fun σ => F σ ^ 2) ≤ S^2)
    (hdf : rms (k.gibbs β m) (fun σ => F σ - F (exch x y σ)) ≤ D)
    (hm : ∑ σ, (k.gibbs β m σ - k.goodWeight β m H σ) ≤ E^4) :
    |∑ σ, k.gibbs β m σ * k.residualPair β x y σ * (F σ / b σ * g σ)| ≤
      4 * (c⁻¹ * S * rms (k.goodWeight β m H) (fun σ => g σ - g (exch x y σ)) +
        (c⁻¹ * (S*E)) * (1 + R) + (c⁻¹ * D + c⁻¹ ^ 2 * P * S) * R) := by
  let s := exch x y
  let w := k.gibbs β m
  let v := k.goodWeight β m H
  let u (σ : Config I) := F σ / b σ
  have hw := k.gibbs_nonneg β m
  have hvw (σ) : v σ ≤ w σ := by
    unfold v w goodWeight
    split
    · exact le_rfl
    · exact hw _
  have hdiff := (rms_diff hw g (g ∘ s)).trans (add_le_add hg hgs)
  have h1 := split_product (g := fun σ => g σ - g (s σ))
    (k.good_nonneg β m H) hvw hs he hc hb hf hf4 hm
  have h2 := (rms_quotient_diff (f := F) s hw hc hb hp hv).trans (add_le_add
    (mul_le_mul_of_nonneg_left hdf (by positivity)) (mul_le_mul_of_nonneg_left hf (by positivity)))
  have h3 := (abs_product hw (fun σ => u σ - u (s σ)) (g ∘ s)).trans
    (mul_le_mul h2 hgs (rms_nonneg _ _) (by positivity))
  rw [k.exchange_ibp β m hxy]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    (h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left hdiff (by positivity)) _))
    h3) (by norm_num : (0:ℝ) ≤ 4))
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num : (0:ℝ) < 2),
    ← sum_add_distrib, mul_sum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
  have h4 : |u σ * g σ - u (s σ) * g (s σ)| ≤
      |u σ| * |g σ - g (s σ)| + |u σ - u (s σ)| * |g (s σ)| := by
    rw [show u σ * g σ - u (s σ) * g (s σ) = u σ * (g σ - g (s σ)) +
      (u σ - u (s σ)) * g (s σ) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
  rw [abs_mul, abs_mul, abs_of_nonneg (hw _)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (k.residualPair_bound β x y σ) (hw _))
    h4 (abs_nonneg _) (mul_nonneg (hw _) (by norm_num))).trans (le_of_eq (by
      simp only [Function.comp_apply, u, s]
      ring))

end Kac
end Kawasaki

