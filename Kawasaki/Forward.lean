import Kawasaki.SampleLimits
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! §2, e:smoothdiff. Iterated forward differences via the one-dimensional
mean value theorem applied to the previous difference along a line. -/
open Filter
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki

def forward {G : Type*} [Add G] (v : G) (f : G → ℝ) : ℕ → G → ℝ
  | 0 => f
  | n+1 => fun x => forward v f n (x+v) - forward v f n x

theorem forward_mul {G : Type*} [Add G] (v : G) (f : G → ℝ) (c : ℝ) (m : ℕ) (x : G) :
    forward v (fun y => c*f y) m x = c*forward v f m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp only [forward, ih, mul_sub]

variable {F : Plane → ℝ} {R : ℝ}

def directional (v : Plane) (F : Plane → ℝ) (x : Plane) := fderiv ℝ F x v

theorem directional_support (hr : ∀ x, F x ≠ 0 → ‖x‖ ≤ R) (v : Plane) :
    ∀ x, directional v F x ≠ 0 → ‖x‖ ≤ R := by
  intro x hx
  by_contra! h
  have he : F =ᶠ[𝓝 x] Function.const Plane 0 := by
    filter_upwards [continuous_norm.continuousAt (lt_mem_nhds h)] with y hy
    exact by_contra fun h' => (not_lt.mpr (hr y h')) hy
  apply hx
  rw [directional, he.fderiv_eq, fderiv_const]; rfl

theorem forward_deriv (h : Differentiable ℝ F) (v w : Plane) (m : ℕ)
    (x : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => forward w F m (x+s • v))
      (forward w (directional v F) m (x+t • v)) t := by
  induction m generalizing x with
  | zero =>
    have ht : HasDerivAt (fun s : ℝ => x+s • v) v t := by
      simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
    exact (h _).hasFDerivAt.comp_hasDerivAt t ht
  | succ m ih =>
    simp only [forward, add_right_comm x (_ • v) w]
    exact (ih (x+w)).sub (ih x)

theorem forward_bound (h : ContDiff ℝ ∞ F) (hr : ∀ x, F x ≠ 0 → ‖x‖ ≤ R)
    (v : Plane) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → ∀ x, |forward (γ • v) F m x| ≤ C*γ^m := by
  induction m generalizing F with
  | zero =>
    obtain ⟨C,hc,hb⟩ := sup_bound h.continuous hr
    exact ⟨C,hc,fun _ _ x => by simpa [forward] using hb x⟩
  | succ m ih =>
    have hd : ContDiff ℝ ∞ (directional v F) :=
      (h.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
    obtain ⟨C,hc,hb⟩ := ih hd (directional_support hr v)
    refine ⟨C,hc,fun γ hγ x => ?_⟩
    have hh := forward_deriv (h.differentiable (by simp)) v (γ • v) m x
    obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope _ _ hγ
      (continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt).continuousOn
      (fun t _ => hh t)
    simp only [zero_smul, add_zero, sub_zero] at ht
    have hdv := hb γ hγ (x+t • v)
    rw [ht, abs_div, abs_of_pos hγ, div_le_iff₀ hγ, mul_assoc, ← pow_succ] at hdv
    exact hdv

theorem forward_support (hr : ∀ x, F x ≠ 0 → ‖x‖ ≤ R) {v : Plane} (hv : ‖v‖ ≤ 1)
    (m : ℕ) : ∀ x, forward v F m x ≠ 0 → ‖x‖ ≤ R + m := by
  induction m with
  | zero => simpa only [forward, Nat.cast_zero, add_zero] using hr
  | succ m ih =>
    intro x hx
    simp only [forward] at hx
    by_cases h : forward v F m x = 0
    · rw [h, sub_zero] at hx
      have ht := norm_sub_le (x+v) v
      rw [add_sub_cancel_right] at ht
      push_cast
      linarith [ih (x+v) hx]
    · push_cast; linarith [ih x h]

end Kawasaki
