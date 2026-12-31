import Kawasaki.AuxVariation
import Kawasaki.Exceptional

/-! The two bounds in (e:lbound), with |m|δ equal to |spinMean|
and an explicit lower bound on the slope. -/
open Real Finset
noncomputable section
namespace Kawasaki.Kac
variable {I : Type*} [Fintype I] [Nonempty I] (k : Kac I) (β : ℝ) (σ : Config I)

theorem chem_estimate (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) (r R : ℝ)
    (h : ∀ x, |tanh (β*k.field σ x) - r*k.field σ x| ≤ R) :
    slopeMin 5 * |k.chemical β σ| ≤ |1-r| * |spinMean σ| + R := by
  have hn : (0:ℝ) < Fintype.card I := by positivity
  have hm : |(mag σ:ℝ)| = Fintype.card I * |spinMean σ| := by
    rw [spinMean,abs_div,abs_of_pos hn,mul_div_cancel₀ _ hn.ne']
  have he := k.spinResponse_lower β σ hβ (k.chemical_bound β σ hβ hσ)
    (show |(0:ℝ)| ≤ 3 by norm_num)
  rw [sub_zero,k.chemical_eq β σ (by linarith)] at he
  have h₀ : |k.spinResponse β σ 0 - r*(mag σ:ℝ)| ≤ Fintype.card I*R := by
    rw [spinResponse,← k.field_sum σ,mul_sum,← sum_sub_distrib]
    simp only [add_zero]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) fun x _ => h x
  apply le_of_mul_le_mul_left _ hn
  apply he.trans
  apply (abs_sub_le _ (r*(mag σ:ℝ)) _).trans
  rw [abs_sub_comm (r*_),← one_sub_mul,abs_mul,hm]
  linarith

theorem field_beta_max (hβ : |β| ≤ 2) (x : I) :
    |β*k.field σ x| ≤ 2*k.maxField σ := by
  rw [abs_mul]
  exact mul_le_mul hβ (k.maxField_ge _ _) (abs_nonneg _) (by norm_num)

theorem chemical_linear (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) :
    |k.chemical β σ| ≤ (|spinMean σ|+2*k.maxField σ)/slopeMin 5 := by
  rw [le_div_iff₀' (slopeMin_pos _)]
  have h (x : I) : |tanh (β*k.field σ x)-0*k.field σ x| ≤ 2*k.maxField σ := by
    rw [zero_mul,sub_zero]
    exact (tanh_abs _).trans (k.field_beta_max β σ hβ x)
  simpa using k.chem_estimate β σ hβ hσ 0 _ h

theorem chemical_cubic (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) :
    |k.chemical β σ| ≤ (|β-1| * |spinMean σ|+8*k.maxField σ^3)/slopeMin 5 := by
  rw [le_div_iff₀' (slopeMin_pos _),abs_sub_comm β]
  apply k.chem_estimate β σ hβ hσ
  intro x
  apply (tanh_cubic _).trans
  apply (pow_le_pow_left₀ (abs_nonneg _) (k.field_beta_max β σ hβ x) 3).trans
  exact le_of_eq (by ring)

def targetSize := 2*k.maxField σ + (|spinMean σ|+2*k.maxField σ)/slopeMin 5

theorem targetSize_nonneg : 0 ≤ k.targetSize σ := by
  have := k.maxField_nonneg σ
  have := slopeMin_pos 5
  unfold targetSize
  positivity

theorem auxTarget_small (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2) (x : I) :
    |k.auxTarget β σ x| ≤ k.targetSize σ :=
  (tanh_abs _).trans ((abs_add_le _ _).trans
    (add_le_add (k.field_beta_max β σ hβ x) (k.chemical_linear β σ hβ hσ)))

end Kawasaki.Kac
