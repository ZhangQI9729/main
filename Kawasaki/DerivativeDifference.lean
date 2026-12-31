import Kawasaki.TestTopology

/-! The m-th directional difference is controlled by the uniform m-th derivative norm. -/
open MeasureTheory Filter Real UnitAddTorus
open scoped Topology ContDiff Real
noncomputable section
namespace Kawasaki.TorusDist
variable {u : Spectrum} {f : C(Torus,ℂ)} {k : Frequency} {m : ℕ}

theorem forward_jet {F : Plane → ℝ} (h : ContDiff ℝ ∞ F)
    {v : Plane} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t) (hl : t ≤ 1)
    (m : ℕ) (x : Plane) {C : ℝ}
    (hb : ∀ y : Plane, ‖y‖ ≤ ‖x‖ + m → ‖iteratedFDeriv ℝ m F y‖ ≤ C) :
    |forward (t • v) F m x| ≤ C * t^m := by
  induction m generalizing F x with
  | zero =>
    simpa [norm_iteratedFDeriv_zero,forward] using hb x (by simp)
  | succ m ih =>
    have hd : ContDiff ℝ ∞ (fderiv ℝ F) :=
      h.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
    have hh := forward_deriv (h.differentiable (by simp)) v (t • v) m x
    obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ _ ht
      (continuous_iff_continuousAt.mpr fun u => (hh u).continuousAt).continuousOn
      (fun u _ => hh u)
    have hn : ‖x + s • v‖ ≤ ‖x‖ + 1 := by
      apply (norm_add_le _ _).trans
      rw [norm_smul,hv,norm_eq_abs,abs_of_pos hs.1,mul_one]
      exact add_le_add le_rfl (hs.2.le.trans hl)
    have hf : ContDiff ℝ ∞ (directional v F) := hd.clm_apply contDiff_const
    have hi : |forward (t • v) (directional v F) m (x+s • v)| ≤ C*t^m := by
      apply ih hf
      intro y hy
      apply (norm_iteratedFDeriv_clm_apply_const (c := v) hd.contDiffAt (order_le m)).trans
      rw [hv,one_mul,norm_iteratedFDeriv_fderiv]
      apply hb
      push_cast
      linarith
    simp only [zero_smul,add_zero,sub_zero] at he
    rwa [he,abs_div,abs_of_pos ht,div_le_iff₀ ht,mul_assoc,← pow_succ] at hi

theorem projected_bound (φ : Test) (l : ℂ →L[ℝ] ℝ) (m : ℕ) (i : Fin 2)
    {t : ℝ} (ht : 0 < t) (hl : t ≤ 1) (x : Plane) (hx : ‖x‖ ≤ 1) :
    |l (differenceT (wrapT (t • unitVector i)) φ.val m (wrapT x))| ≤
      ‖l‖ * ‖jets φ m (m+1)‖ * t^m := by
  have hf : ContDiff ℝ ∞ (fun z => φ.val (wrapT z)) := φ.property
  erw [differenceT_apply l.toLinearMap]
  apply forward_jet (l.contDiff.comp hf) (unitVector_norm i) ht hl
  intro y hy
  refine (l.norm_iteratedFDeriv_comp_left hf.contDiffAt (order_le m)).trans ?_
  exact mul_le_mul_of_nonneg_left ((jets φ m (m+1)).norm_coe_le_norm
    ⟨y,by rw [Metric.mem_closedBall,dist_zero_right]; push_cast; linarith⟩) (norm_nonneg _)

end Kawasaki.TorusDist

