import Kawasaki.SampledThermal

/-! The local estimates use only positive-power bounds on the maximum field.
All constants are uniform in the lattice size. -/
open Filter Real Finset
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
open Kac

def FieldMoments (size : ℕ → ℕ) (K : ∀ n, Kac (Grid (size n))) (β : ℕ → ℝ)
    (m : ℕ → ℤ) (g b : ℝ) :=
  ∀ j : ℕ, ∀ ζ : ℝ, 0 < ζ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    let ε := mesh (size n)
    ∑ σ, (K n).gibbs (β n) (m n) σ * (K n).fieldRatio (rangeParam g b ε) σ ^ j ≤
      C * (ε^(-ζ))^j

namespace FieldMoments
variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
    {β : ℕ → ℝ} {m : ℕ → ℤ} {g b T ζ : ℝ}
    (h : FieldMoments size K β m g b)
include h

theorem high (hg : 0 < g) (hz : 0 < ζ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let ε := mesh (size n)
      ∑ σ, (K n).gibbs (β n) (m n) σ * ((K n).maxField σ)^j ≤
        C * (rangeParam g b ε * ε ^ (-ζ/2))^j := by
  obtain ⟨C,hC,hm⟩ := h j (ζ/2) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [hm] with n hn
  let γ := rangeParam g b (mesh (size n))
  have hγ : 0 < γ := range_positive hg _ _
  have ht := mul_le_mul_of_nonneg_left hn (show 0 ≤ γ^j by positivity)
  rw [mul_sum] at ht
  apply le_trans _ (ht.trans_eq (by rw [neg_div, mul_pow, mul_left_comm]))
  refine sum_le_sum fun σ _ => ?_
  rw [mul_left_comm (γ^j), ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ ((K n).gibbs_nonneg _ _ _)
  apply pow_le_pow_left₀ ((K n).maxField_nonneg _)
  change _ ≤ γ * (1+ (K n).maxField σ / γ)
  rw [mul_add, mul_div_cancel₀ _ hγ.ne', mul_one]
  exact le_add_of_nonneg_left hγ.le

theorem majorant (hz : 0 < ζ) (hT : 1 ≤ T) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ∑ σ, (K n).gibbs (β n) (m n) σ * thermalMajorant (K n) g b T (ζ/2) σ ^ j ≤
        C * (mesh (size n)^(-ζ))^j := by
  obtain ⟨D,hD,hm⟩ := h (3*j) (ζ/6) (by positivity)
  have ht : 0 < T := zero_lt_one.trans_le hT
  refine ⟨T^j*D, by positivity, ?_⟩
  filter_upwards [hm] with n hn
  let ε := mesh (size n)
  have he : 0 < ε := mesh_pos _
  have hu := mul_le_mul_of_nonneg_left hn (show 0 ≤ (T*ε^(-(ζ/2)))^j by positivity)
  rw [mul_sum] at hu
  apply le_trans _ (hu.trans_eq ?_)
  · exact le_of_eq (sum_congr rfl fun σ _ => by
      rw [thermalMajorant, mul_pow _ (_ ^ 3), ← pow_mul, mul_left_comm])
  · change (T*ε^(-(ζ/2)))^j * (D * (ε^(-(ζ/6)))^(3*j)) = T^j*D * (ε^(-ζ))^j
    rw [mul_pow, pow_mul, ← Real.rpow_mul_natCast he.le (-(ζ/6)) 3,
      mul_mul_mul_comm, ← mul_pow, ← Real.rpow_add he,
      show -(ζ/2)+ -(ζ/6)*(↑(3:ℕ):ℝ) = -ζ by push_cast; ring]

theorem sixth (hz : 0 < ζ) (hT : 1 ≤ T) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop,
      rms ((K n).gibbs (β n) (m n))
        (fun σ => thermalMajorant (K n) g b T (ζ/12) σ ^ 6) ≤
          M * mesh (size n) ^ (-ζ) := by
  obtain ⟨C,hC,hm⟩ := h.majorant (by positivity : 0 < ζ/6) hT 12
  refine ⟨1+√C,le_add_of_nonneg_right (sqrt_nonneg _),?_⟩
  filter_upwards [hm] with n hn
  have he := mesh_pos (size n)
  have heq : (mesh (size n)^(-(ζ/6)))^12 = (mesh (size n)^(-ζ))^2 := by
    rw [← Real.rpow_mul_natCast he.le, ← Real.rpow_mul_natCast he.le]
    congr 1; push_cast; ring
  rw [heq, show ζ/6/2 = ζ/12 by ring] at hn
  apply rms_le (by positivity)
  simp only [← pow_mul, show 6*2 = 12 by decide]
  apply hn.trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ((Real.sq_sqrt hC.le).ge.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) (le_add_of_nonneg_left zero_le_one) 2)) (sq_nonneg _)

end FieldMoments
end Kawasaki
