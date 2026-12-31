import Kawasaki.AuxDrift

/-! The ordered-pair identity in §4 (e:pairbr) and the variance
identity used to project the jump bracket to the zero-mean space. -/
open Real Finset
noncomputable section
namespace Kawasaki
variable {I : Type*} [Fintype I] (u : I → ℝ)

def centerVec (x : I) := u x - (∑ z, u z)/Fintype.card I

theorem centerVec_sum [Nonempty I] : ∑ x, centerVec u x = 0 := by
  simp only [centerVec,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (by positivity),sub_self]

theorem weighted_pair_sq (w : I → ℝ) :
    (∑ x, ∑ y, w x*w y*(u x-u y)^2) =
      2*(∑ x, w x)*(∑ x, w x*u x^2)-2*(∑ x, w x*u x)^2 := by
  have h (x y : I) : w x*w y*(u x-u y)^2 =
      w x*u x^2 * w y + w x*(w y*u y^2) - 2*((w x*u x)*(w y*u y)) := by ring
  simp only [h,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  ring

theorem pair_sq_zero_mean (hu : ∑ x, u x = 0) :
    (∑ x, ∑ y, (u x-u y)^2) = 2*Fintype.card I*(∑ x, u x^2) := by
  simpa [hu] using weighted_pair_sq u (fun _ => 1)

theorem pair_sq [Nonempty I] :
    (∑ x, ∑ y, (u x-u y)^2) = 2*Fintype.card I*(∑ x, centerVec u x ^ 2) := by
  rw [← pair_sq_zero_mean _ (centerVec_sum u)]
  simp only [centerVec,sub_sub_sub_cancel_right]

def allowedPair (σ : Config I) (x y : I) : ℝ :=
  if σ x = true ∧ σ y = false then 1 else 0

omit [Fintype I] in
theorem allowedPair_symm (σ : Config I) (x y : I) :
    allowedPair σ x y + allowedPair σ y x = (1-spin σ x*spin σ y)/2 := by
  cases hx : σ x <;> cases hy : σ y <;> norm_num [allowedPair,spin,hx,hy]

theorem allowed_pair_sq (σ : Config I) (hu : ∑ x, u x = 0) :
    (∑ x, ∑ y, allowedPair σ x y*(u x-u y)^2) =
      (Fintype.card I : ℝ)/2*(∑ x, u x^2) -
      (mag σ:ℝ)/2*(∑ x, spin σ x*u x^2) + (∑ x, spin σ x*u x)^2/2 := by
  have h (x y : I) : allowedPair σ x y*(u x-u y)^2 + allowedPair σ y x*(u y-u x)^2 =
      ((u x-u y)^2-spin σ x*spin σ y*(u x-u y)^2)/2 := by
    rw [sub_sq_comm (u y),← add_mul,allowedPair_symm]
    ring
  have ht := sum_congr (s₁ := univ) rfl (fun x _ =>
    sum_congr (s₁ := univ) rfl fun y _ => h x y)
  simp only [sum_add_distrib,← sum_div,sum_sub_distrib] at ht
  rw [sum_comm, pair_sq_zero_mean u hu,weighted_pair_sq] at ht
  rw [sum_comm,mag_real]
  linarith

end Kawasaki
