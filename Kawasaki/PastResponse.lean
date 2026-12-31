import Kawasaki.PastIntegral

/-! The right derivative uses the post-jump value at the lower
endpoint. It holds at every time, including the jump times. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {a s t C : ℝ} {u : ℝ → ℝ}

theorem pastExp_step (ha : 0 < a) (hm : Measurable u) (hu : ∀ r, |u r| ≤ C)
    (hst : s ≤ t) (he : ∀ r, s ≤ r → r ≤ t → u r = u s) :
    pastExp a u t = exp (a*(s-t))*(pastExp a u s-u s/a)+u s/a := by
  rw [pastExp_split ha hm hu]
  have h₀ : (∫ r in s..t, exp (a*(r-t))*u r) =
      exp (-(a*t)) * (∫ r in s..t, exp (a*r)) * u s := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hst] at hr
    dsimp only
    rw [he r hr.1 hr.2,← exp_add]
    ring_nf
  rw [h₀,← intervalIntegral.integral_Iic_sub_Iic (integrableOn_exp_mul_Iic ha s)
    (integrableOn_exp_mul_Iic ha t),integral_exp_mul_Iic ha,integral_exp_mul_Iic ha,
    mul_sub (exp _),← mul_div_assoc,← mul_div_assoc,← exp_add,← exp_add,neg_add_cancel,exp_zero,
    show -(a*t)+a*s = a*(s-t) by ring]
  ring

theorem pastExp_right (ha : 0 < a) (hm : Measurable u) (hu : ∀ r, |u r| ≤ C)
    (hr : ∃ b > s, ∀ r, s ≤ r → r < b → u r = u s) :
    HasDerivWithinAt (pastExp a u) (u s-a*pastExp a u s) (Ici s) s := by
  obtain ⟨b,hb,he⟩ := hr
  have hd := ((((hasDerivAt_id' s).const_sub s).const_mul a).exp.mul_const
    (pastExp a u s-u s/a)).add_const (u s/a)
  have h' := hd.hasDerivWithinAt (s := Ici s)
  simp only [sub_self,mul_zero,exp_zero] at h'
  convert h'.congr_of_eventuallyEq (f₁ := pastExp a u) ?_ ?_ using 1
  · field_simp
    ring
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with t ht ht'
    exact pastExp_step ha hm hu ht fun r h₁ h₂ => he r h₁ (lt_of_le_of_lt h₂ ht')
  · simp

end Kawasaki
