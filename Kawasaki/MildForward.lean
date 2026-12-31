import Kawasaki.MildSymbol

/-! Uniform control of finite differences with an exponential decay factor. -/
open MeasureTheory Filter Set Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ}
    {A B C D G K R ν χ s t a b : ℝ} {u v : Spectrum} {J j : ℕ} {k : Frequency}
open Finset
variable {F : ℝ → Spectrum} {z : Spectrum} {f : ℝ → ℝ} {r T : ℝ}

variable {P g : Plane → ℝ} {c d γ : ℝ} {L : ℝ} {m : ℕ}
open scoped ComplexConjugate

theorem damp_forward (hP : ContDiff ℝ ∞ P) (hg : ContDiff ℝ ∞ g)
    (hr : ∀ x, P x ≠ 0 → ‖x‖ ≤ 2) (hs : ∀ x, P x ≠ 0 → c ≤ g x)
    (v : Plane) (m : ℕ) (ha : a < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ γ : ℝ, 0 < γ → ∀ x,
      |forward (γ • v) (damp P g t) m x| ≤ C * exp (-a*t) * γ^m := by
  induction m generalizing P a with
  | zero =>
    obtain ⟨C,hC,h⟩ := sup_bound hP.continuous hr
    refine ⟨C,hC,fun t ht _ _ x => ?_⟩
    rw [forward,damp,abs_mul,abs_of_pos (exp_pos _),pow_zero,mul_one]
    by_cases hx : P x = 0
    · rw [hx,abs_zero,zero_mul]; positivity
    exact mul_le_mul (h x) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (ha.le.trans (hs x hx))) ht))
      (exp_pos _).le hC.le
  | succ m ih =>
    obtain ⟨b,hab,hbc⟩ := exists_between ha
    have smooth {Q : Plane → ℝ} (h : ContDiff ℝ ∞ Q) : ContDiff ℝ ∞ (directional v Q) :=
      (h.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
    obtain ⟨A,hA,h₁⟩ := ih (smooth hP) (directional_support hr v)
      (gap_directional hg.continuous hs v) ha
    obtain ⟨B,hB,h₂⟩ := ih (hP.mul (smooth hg))
      (fun x hx => hr x (left_ne_zero_of_mul hx)) (fun x hx => hs x (left_ne_zero_of_mul hx)) hbc
    have hb := sub_pos.mpr hab
    refine ⟨A + B*(b-a)⁻¹,by positivity,fun t ht γ hγ x => ?_⟩
    have hd : Differentiable ℝ (damp P g t) :=
      (hP.differentiable (by simp)).mul (((hg.differentiable (by simp)).neg.mul_const t).exp)
    have hh := forward_deriv hd v (γ • v) m x
    obtain ⟨u,_,hu⟩ := exists_hasDerivAt_eq_slope _ _ hγ
      (continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt).continuousOn
      (fun t _ => hh t)
    simp only [zero_smul,add_zero,sub_zero] at hu
    have hdv : |forward (γ • v) (directional v (damp P g t)) m (x+u • v)| ≤
        (A + B*(b-a)⁻¹) * exp (-a*t) * γ^m := by
      rw [derivative_symbol hP hg,forward_linear]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_nonneg ht,add_mul,add_mul]
      refine add_le_add (h₁ t ht γ hγ _) ((mul_le_mul_of_nonneg_left (h₂ t ht γ hγ _) ht).trans ?_)
      calc
        _ = B*(t*exp (-b*t))*γ^m := by ring
        _ ≤ B*((b-a)⁻¹*exp (-a*t))*γ^m := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (slack_exp hab) hB.le) (by positivity)
        _ = _ := by ring
    rw [hu,abs_div,abs_of_pos hγ,div_le_iff₀ hγ,mul_assoc _ (γ^m),← pow_succ] at hdv
    exact hdv

end Kawasaki.Comparison

