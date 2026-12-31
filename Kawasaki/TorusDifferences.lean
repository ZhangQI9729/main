import Kawasaki.TorusSmooth

/-! Uniform difference bounds from smoothness of the lift. Only compact
subsets are used to estimate derivatives of the periodic function. -/
open Real
open scoped ContDiff
noncomputable section
namespace Kawasaki

theorem forward_local {F : Plane → ℝ} (h : ContDiff ℝ ∞ F) {v : Plane} (hv : ‖v‖ = 1)
    (m : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ x : Plane, ‖x‖ ≤ R →
      |forward (γ • v) F m x| ≤ C*γ^m := by
  induction m generalizing F R with
  | zero =>
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Plane) R).exists_bound_of_continuousOn
      h.continuous.continuousOn
    refine ⟨|C|+1, by positivity,fun γ _ _ x hx => ?_⟩
    have ht := hC x (by simpa [Metric.mem_closedBall] using hx)
    rw [Real.norm_eq_abs] at ht
    rw [forward,pow_zero,mul_one]
    linarith [le_abs_self C]
  | succ m ih =>
    have hd : ContDiff ℝ ∞ (directional v F) :=
      (h.fderiv_right (by simp : (∞ : WithTop ℕ∞)+1 ≤ ∞)).clm_apply contDiff_const
    obtain ⟨C,hc,hb⟩ := ih hd (R+1)
    refine ⟨C,hc,fun γ hγ hl x hx => ?_⟩
    have hh := forward_deriv (h.differentiable (by simp)) v (γ • v) m x
    obtain ⟨t,ht,hder⟩ := exists_hasDerivAt_eq_slope _ _ hγ
      (continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt).continuousOn
      (fun t _ => hh t)
    have hbound : ‖x+t • v‖ ≤ R+1 := by
      apply (norm_add_le _ _).trans
      rw [norm_smul,hv,Real.norm_eq_abs,abs_of_pos ht.1,mul_one]
      exact add_le_add hx (ht.2.le.trans hl)
    have hdv := hb γ hγ hl (x+t • v) hbound
    simp only [zero_smul,add_zero,sub_zero] at hder
    rwa [hder,abs_div,abs_of_pos hγ,div_le_iff₀ hγ,mul_assoc,← pow_succ] at hdv

theorem SmoothT.diff_axis {f : C(Torus,ℂ)} (hf : SmoothT f) (m : ℕ) (i : Fin 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖differenceT (wrapT (t • unitVector i)) f m‖ ≤ C*t^m := by
  obtain ⟨A,hA,ha⟩ := forward_local (Complex.reCLM.contDiff.comp hf) (unitVector_norm i) m 1
  obtain ⟨B,hB,hb⟩ := forward_local (Complex.imCLM.contDiff.comp hf) (unitVector_norm i) m 1
  refine ⟨A+B, by positivity,fun t ht hl => ?_⟩
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro v
  obtain ⟨x,hx,rfl⟩ := wrapT_surj v
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [add_mul]
  have he := ha t ht hl x hx
  have hi := hb t ht hl x hx
  erw [← differenceT_apply Complex.reCLM.toLinearMap (t • unitVector i) f m x] at he
  erw [← differenceT_apply Complex.imCLM.toLinearMap (t • unitVector i) f m x] at hi
  exact add_le_add he hi

theorem SmoothT.differences {f : C(Torus,ℂ)} (hf : SmoothT f) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Fin 2, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖differenceT (wrapT (t • unitVector i)) f m‖ ≤ C*t^m := by
  obtain ⟨A,hA,ha⟩ := hf.diff_axis m 0
  obtain ⟨B,hB,hb⟩ := hf.diff_axis m 1
  refine ⟨A+B,by positivity,fun i t ht hl => ?_⟩
  fin_cases i
  · exact (ha t ht hl).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (hb t ht hl).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Kawasaki
