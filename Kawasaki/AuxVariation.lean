import Kawasaki.Chemical

/-! §3. A change at two endpoints perturbs the Lagrange multiplier
by O(1/n), with constants independent of the kernel and volume. -/
open Real Finset
noncomputable section
namespace Kawasaki

def chemCost := 8 / slopeMin 5
theorem chemCost_pos : 0 < chemCost := div_pos (by norm_num) (slopeMin_pos _)

namespace Kac
variable {I : Type*} [Fintype I] (k : Kac I) (β : ℝ) (σ : Config I)

theorem spinResponse_lower (hβ : |β| ≤ 2) {a b : ℝ} (ha : |a| ≤ 3) (hb : |b| ≤ 3) :
    Fintype.card I * (slopeMin 5 * |a-b|) ≤ |k.spinResponse β σ a - k.spinResponse β σ b| := by
  have H (u v : ℝ) (hu : |u| ≤ 3) (hv : |v| ≤ 3) (huv : v ≤ u) :
      Fintype.card I * (slopeMin 5 * |u-v|) ≤ |k.spinResponse β σ u - k.spinResponse β σ v| := by
    apply le_trans _ (le_abs_self _)
    rw [spinResponse,spinResponse,← sum_sub_distrib]
    have H₀ (x : I) :
        slopeMin 5 * |u-v| ≤ tanh (β*k.field σ x + u) - tanh (β*k.field σ x + v) := by
      have hx := k.field_beta β σ x
      have h := tanh_lower
        (show |β*k.field σ x + u| ≤ 5 from (abs_add_le _ _).trans (by linarith))
        (show |β*k.field σ x + v| ≤ 5 from (abs_add_le _ _).trans (by linarith))
      rwa [add_sub_add_left_eq_sub,abs_of_nonneg (sub_nonneg.mpr
        (tanh_strict.monotone (add_le_add_right huv (β*k.field σ x))))] at h
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun x _ => H₀ x)
  rcases le_total b a with h|h
  · exact H a b ha hb h
  · rw [abs_sub_comm,abs_sub_comm (k.spinResponse _ _ _)]
    exact H b a hb ha h

variable [DecidableEq I] (x y : I)

theorem field_exch_total :
    ∑ z, |k.field (exch x y σ) z - k.field σ z| ≤ 4 := by
  calc
    _ ≤ ∑ z, 2*(k.K y z + k.K x z) := by
      apply sum_le_sum; intro z _
      rw [k.field_exch,abs_mul,k.symm z y,k.symm z x]
      apply mul_le_mul (spin_diff_le _ _ _) _ (abs_nonneg _) (by norm_num)
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (k.nonneg _ _),
        abs_of_nonneg (k.nonneg _ _)])
    _ = _ := by rw [← mul_sum,sum_add_distrib,k.mass,k.mass]; norm_num

theorem response_variation (hβ : |β| ≤ 2) (a : ℝ) :
    |k.spinResponse β (exch x y σ) a - k.spinResponse β σ a| ≤ 8 := by
  rw [spinResponse,spinResponse,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ z, 2*|k.field (exch x y σ) z - k.field σ z| := by
      apply sum_le_sum; intro z _
      apply (tanh_lip _ _).trans
      rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul]
      exact mul_le_mul_of_nonneg_right hβ (abs_nonneg _)
    _ ≤ _ := by rw [← mul_sum]; linarith [k.field_exch_total σ x y]

variable [Nonempty I]

theorem chemical_variation (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) :
    Fintype.card I * |k.chemical β (exch x y σ) - k.chemical β σ| ≤ chemCost := by
  have hs : |spinMean (exch x y σ)| ≤ 1/2 := by rwa [spinMean_exch]
  have h := k.spinResponse_lower β (exch x y σ) hβ
    (k.chemical_bound β _ hβ hs) (k.chemical_bound β _ hβ hσ)
  rw [k.chemical_eq β _ (by linarith),mag_exch,← k.chemical_eq β σ (by linarith),
    abs_sub_comm _ (k.spinResponse _ _ _)] at h
  rw [chemCost,le_div_iff₀ (slopeMin_pos _)]
  linarith [h.trans (k.response_variation β σ x y hβ (k.chemical β σ))]

theorem auxTarget_diff (hβ : |β| ≤ 2) (z : I) :
    |k.auxTarget β (exch x y σ) z - k.auxTarget β σ z| ≤
      2 * |k.field (exch x y σ) z - k.field σ z| +
      |k.chemical β (exch x y σ) - k.chemical β σ| := by
  apply (tanh_lip _ _).trans
  rw [auxArgument,auxArgument,add_sub_add_comm,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  gcongr

theorem auxTarget_variation (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) :
    ∑ z, |k.auxTarget β (exch x y σ) z - k.auxTarget β σ z| ≤ 8 + chemCost := by
  apply (sum_le_sum (fun z _ => k.auxTarget_diff β σ x y hβ z)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  exact add_le_add (by linarith [k.field_exch_total σ x y])
    (k.chemical_variation β σ x y hβ hσ)

theorem auxTarget_endpoint (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2)
    {z : I} (hz : z = x ∨ z = y) :
    |k.auxTarget β (exch x y σ) z - k.auxTarget β σ z| ≤
      4 * k.K x y + chemCost / Fintype.card I := by
  apply (k.auxTarget_diff β σ x y hβ z).trans
  have he : |k.K z y - k.K z x| = k.K x y := by
    rcases hz with rfl|rfl
    · rw [k.diag,sub_zero,abs_of_nonneg (k.nonneg _ _)]
    · rw [k.diag,zero_sub,abs_neg,k.symm,abs_of_nonneg (k.nonneg _ _)]
  rw [k.field_exch,abs_mul,he]
  apply add_le_add
  · nlinarith [mul_le_mul_of_nonneg_right (spin_diff_le σ x y) (k.nonneg x y)]
  · rw [le_div_iff₀ (by positivity),mul_comm]
    exact k.chemical_variation β σ x y hβ hσ

end Kac
end Kawasaki
