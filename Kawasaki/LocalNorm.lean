import Kawasaki.PhysicalCurrent

/-! Finite probability bounds at all real exponents using integer moments. -/
open MeasureTheory Filter Finset Real
open scoped Topology ContDiff ENNReal
noncomputable section
namespace Kawasaki
open Kac
variable {N : ℕ} {k : Kac (Grid N)} {P : Grid N → ℝ} {β γ u p a L ζ : ℝ}
  {W f : Config (Grid N) → ℝ} {m : ℤ} {j : ℕ}

def gibbsLp (k : Kac (Grid N)) (β : ℝ) (m : ℤ) (p : ℝ) (f : Config (Grid N) → ℝ) :=
  (∑ σ, k.gibbs β m σ * |f σ|^p) ^ p⁻¹

theorem normalized_power (hp : 0 < p) (hj : p ≤ j) {x : ℝ} (hx : 0 ≤ x) :
    x^p ≤ 1 + x^j := by
  rcases le_total x 1 with h|h
  · exact (rpow_le_one hx h hp.le).trans (le_add_of_nonneg_right (by positivity))
  exact le_add_of_nonneg_of_le zero_le_one
    ((rpow_le_rpow_of_exponent_le h hj).trans_eq (rpow_natCast _ _))

theorem gibbs_norm_le (hp : 0 < p) (hj : p ≤ j) (hL : 0 < L) (ha : 0 ≤ a) {C : ℝ}
    (hW : ∀ σ, 0 ≤ W σ) (hf : ∀ σ, |f σ| ≤ a * W σ)
    (hm : ∑ σ, k.gibbs β m σ * W σ ^ j ≤ C * L^j) :
    gibbsLp k β m p f ≤ a * L * (1+C) ^ p⁻¹ := by
  have hb : ∑ σ, k.gibbs β m σ * (W σ/L)^j ≤ C := by
    simp only [div_pow,← mul_div_assoc,← sum_div]
    exact (div_le_iff₀ (by positivity)).mpr hm
  have hu : ∑ σ, k.gibbs β m σ * (W σ/L)^p ≤ 1+C := by
    refine le_trans (sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (normalized_power hp hj (div_nonneg (hW σ) hL.le))
        (k.gibbs_nonneg _ _ _)) ?_
    simp only [mul_add,mul_one,sum_add_distrib]
    exact add_le_add (k.gibbs_sum_le _ _) hb
  have he : ∑ σ, k.gibbs β m σ * |f σ|^p ≤ (a*L)^p*(1+C) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun σ _ => ?_
    rw [mul_left_comm,← mul_rpow (by positivity) (div_nonneg (hW σ) hL.le),
      mul_assoc,mul_div_cancel₀ _ hL.ne']
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) (hf σ) hp.le)
      (k.gibbs_nonneg _ _ _)
  apply (rpow_le_rpow (sum_nonneg fun _ _ => mul_nonneg
    (k.gibbs_nonneg _ _ _) (by positivity)) he (by positivity : 0 ≤ p⁻¹)).trans_eq
  have hc : 0 ≤ 1+C := (sum_nonneg fun _ _ => mul_nonneg (k.gibbs_nonneg _ _ _)
    (rpow_nonneg (div_nonneg (hW _) hL.le) _)).trans hu
  rw [mul_rpow (by positivity) hc,← rpow_mul (by positivity),mul_inv_cancel₀ hp.ne',rpow_one]

end Kawasaki

