import Kawasaki.Average

/-! §5, e:convp. Mixed differences of a fixed smooth averaging profile. -/
open Filter
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki

def mixed {G : Type*} [AddCommGroup G] (v : Fin 2 → G) (f : G → ℝ) :
    List (Fin 2) → G → ℝ
  | [] => f
  | i::l => delta (v i) (mixed v f l)

theorem mixed_mul {G : Type*} [AddCommGroup G] (v : Fin 2 → G) (f : G → ℝ)
    (l : List (Fin 2)) (c : ℝ) (x : G) :
    mixed v (fun y => c*f y) l x = c*mixed v f l x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp only [mixed, delta, ih, mul_sub]

variable {N : ℕ} {F : Plane → ℝ} {R γ : ℝ}

theorem mixed_deriv (h : Differentiable ℝ F) (v : Plane) (w : Fin 2 → Plane)
    (l : List (Fin 2)) (x : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mixed w F l (x+s • v))
      (mixed w (directional v F) l (x+t • v)) t := by
  induction l generalizing x with
  | nil => exact forward_deriv h v 0 0 x t
  | cons i l ih =>
    simp only [mixed, delta, add_right_comm x (_ • v) (w i)]
    exact (ih (x+w i)).sub (ih x)

def scaledAxes (γ : ℝ) := fun i => γ • unitVector i

theorem mixed_mvt (hf : Differentiable ℝ F) (hγ : 0 < γ) (l : List (Fin 2))
    (i : Fin 2) (x : Plane) :
    ∃ y, mixed (scaledAxes γ) F (i::l) x =
      mixed (scaledAxes γ) (directional (unitVector i) F) l y * γ := by
  have hh := mixed_deriv hf (unitVector i) (scaledAxes γ) l x
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope _ _ hγ
    (continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt).continuousOn
    (fun t _ => hh t)
  simp only [zero_smul, add_zero, sub_zero] at ht
  exact ⟨_, ((eq_div_iff hγ.ne').mp ht).symm⟩

theorem mixed_bound (h : ContDiff ℝ ∞ F) (hr : ∀ x, F x ≠ 0 → ‖x‖ ≤ R) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : List (Fin 2), l.length = m → ∀ γ : ℝ, 0 < γ → ∀ x,
      |mixed (scaledAxes γ) F l x| ≤ C*γ^m := by
  induction m generalizing F with
  | zero =>
    obtain ⟨C,hc,hb⟩ := sup_bound h.continuous hr
    refine ⟨C,hc,fun l hl γ _ x => ?_⟩
    simp only [List.length_eq_zero_iff.mp hl, mixed, pow_zero, mul_one]; exact hb _
  | succ m ih =>
    have hd (i : Fin 2) : ContDiff ℝ ∞ (directional (unitVector i) F) :=
      (h.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const
    obtain ⟨C,hc,hc'⟩ := ih (hd 0) (directional_support hr _)
    obtain ⟨D,_,hd'⟩ := ih (hd 1) (directional_support hr _)
    refine ⟨max C D, hc.trans_le (le_max_left _ _), ?_⟩
    rintro (_|⟨i,l⟩) hl γ hγ x
    · simp at hl
    simp only [List.length_cons, Nat.succ.injEq] at hl
    obtain ⟨y,hy⟩ := mixed_mvt (h.differentiable (by simp)) hγ l i x
    rw [hy, abs_mul, abs_of_pos hγ, pow_succ, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hγ.le
    fin_cases i
    · exact (hc' _ hl _ hγ _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (hd' _ hl _ hγ _).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem scaledAxes_norm (hγ : 0 < γ) (i : Fin 2) : ‖scaledAxes γ i‖ = γ := by
  rw [scaledAxes, norm_smul, Real.norm_eq_abs, abs_of_pos hγ, unitVector_norm, mul_one]

theorem mixed_support (hr : ∀ x, F x ≠ 0 → ‖x‖ ≤ R) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (l : List (Fin 2)) : ∀ x, mixed (scaledAxes γ) F l x ≠ 0 → ‖x‖ ≤ R + l.length := by
  induction l with
  | nil => simpa only [mixed, List.length_nil, Nat.cast_zero, add_zero] using hr
  | cons i l ih =>
    intro x hx
    simp only [mixed, delta] at hx
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases h : mixed (scaledAxes γ) F l x = 0
    · rw [h, sub_zero] at hx
      have ht := norm_sub_le (x+scaledAxes γ i) (scaledAxes γ i)
      rw [add_sub_cancel_right, scaledAxes_norm hγ] at ht
      linarith [ih _ hx]
    linarith [ih _ h]

theorem mixed_sample (hr : ∀ x, F x ≠ 0 → ‖x‖ ≤ R)
    (hγ : 0 < γ) (h1 : γ ≤ 1) (l : List (Fin 2)) (h : R+l.length ≤ γ*N) (x : Grid N) :
    mixed (axes N) (fun y => F (samplePoint γ (centered y))) l x =
      mixed (scaledAxes γ) F l (samplePoint γ (centered x)) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h
    have ht := periodic_sample (mixed_support hr hγ h1 l) x (axisIndex i) hγ (by
      rw [samplePoint_axis, norm_smul, Real.norm_eq_abs, abs_of_pos hγ, unitVector_norm]; linarith)
    rw [index_axis, samplePoint_axis] at ht
    have hb : R + (l.length:ℝ) ≤ γ * N := by linarith
    simp only [mixed, delta, ih hb, ht]
    rfl

end Kawasaki
