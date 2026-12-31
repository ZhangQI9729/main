import Kawasaki.PeriodicSample

/-! §2, e:smoothdiff. The sample includes its diagonal for this estimate.
A compactly supported majorant counts all sites even after m differences. -/
open Filter Finset MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki

def boxCutoff (R : ℝ) (x : Plane) := max 0 (R+1-‖x‖)

theorem boxCutoff_support (R : ℝ) : ∀ x, boxCutoff R x ≠ 0 → ‖x‖ ≤ R+1 := by
  intro x hx
  by_contra! ht
  exact hx (max_eq_left (by linarith))

theorem boxCutoff_cont (R : ℝ) : Continuous (boxCutoff R) := by
  unfold boxCutoff
  fun_prop

def restored (F : Plane → ℝ) (γ : ℝ) {N : ℕ} (x : Grid N) :=
  γ^2 / puncturedMass N γ F * F (samplePoint γ (centered x))

variable {N : ℕ} {F : Plane → ℝ} {R γ : ℝ}

theorem restored_eq (F : Plane → ℝ) (γ : ℝ) (x : Grid N) :
    restored F γ x = sampled F γ x +
      if x = 0 then γ^2 / puncturedMass N γ F * F 0 else 0 := by
  rw [restored, sampled, sampledWeight_eq]
  split <;> ring

theorem forward_axes (h : ContDiff ℝ ∞ F) (hr : ∀ x, F x ≠ 0 → ‖x‖ ≤ R) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Fin 2, ∀ t : ℝ, 0 < t → ∀ x,
      |forward (t • unitVector i) F m x| ≤ C*t^m := by
  obtain ⟨C,hC,hc⟩ := forward_bound h hr (unitVector 0) m
  obtain ⟨D,_,hd⟩ := forward_bound h hr (unitVector 1) m
  refine ⟨max C D, hC.trans_le (le_max_left _ _), fun i t ht x => ?_⟩
  fin_cases i
  · exact (hc _ ht _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (hd _ ht _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem restored_diff_bound {m : ℕ} {C : ℝ} (hr : ∀ x, F x ≠ 0 → ‖x‖ ≤ R)
    (hc : 0 < C) (hγ : 0 < γ) (h1 : γ ≤ 1) (h : R+m ≤ γ*N)
    (hm : 1/2 ≤ puncturedMass N γ F) (i : Fin 2)
    (hC : ∀ x, |forward (γ • unitVector i) F m x| ≤ C*γ^m) (x : Grid N) :
    |forward (axes N i) (restored F γ) m x| ≤
      2*C*γ^m * (γ^2 * boxCutoff (R+m) (samplePoint γ (centered x))) := by
  have hp : 0 < puncturedMass N γ F := by linarith
  have hb : γ^2 / puncturedMass N γ F ≤ 2*γ^2 := by
    rw [div_le_iff₀ hp]; nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg γ)]
  unfold restored
  rw [forward_mul, forward_sample hr hγ h1 i m h, abs_mul, abs_of_pos (by positivity :
    0 < γ^2 / puncturedMass N γ F)]
  let y := samplePoint γ (centered x)
  by_cases hz : forward (γ • unitVector i) F m y = 0
  · change _ * |forward (γ • unitVector i) F m y| ≤ _
    rw [hz, abs_zero, mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (le_max_left _ _))
  have hy := forward_support hr (v := γ • unitVector i) (by
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hγ, unitVector_norm, mul_one]) m y hz
  have hcut : 1 ≤ boxCutoff (R+m) y := le_max_of_le_right (by linarith)
  refine (mul_le_mul hb (hC _) (abs_nonneg _) (by positivity)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hcut (sq_nonneg _)) (show 0 ≤ 2*C*γ^m by positivity))
  exact le_of_eq (by ring)

theorem RadialProfile.smoothdiff (h : RadialProfile F R) (hf : ContDiff ℝ ∞ F)
    {size : ℕ → ℕ} {s : ℕ → ℝ} (hp : ∀ n, 0 < s n)
    (h0 : Tendsto s atTop (𝓝 0)) (hs : Tendsto (fun n => s n * size n) atTop atTop)
    (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ i : Fin 2,
      ∑ x : Grid (size n), |forward (axes (size n) i) (restored F (s n)) m x| ≤
        B * s n ^ m := by
  obtain ⟨C,hC,hb⟩ := forward_axes hf h.box m
  let H := boxCutoff (|R|+m)
  let D := |∫ x, H x|+1
  have hD : 0 < D := by unfold D; positivity
  have hlt : (∫ x, H x) < D := by unfold D; linarith [le_abs_self (∫ x, H x)]
  have ht := gridMass_limit hp h0 hs (boxCutoff_cont (|R|+m)) (boxCutoff_support _)
  refine ⟨2*C*D, by positivity, ?_⟩
  filter_upwards [ht.eventually (ge_mem_nhds hlt), h.mass_half hp h0 hs,
    h0.eventually (ge_mem_nhds zero_lt_one), hs.eventually (eventually_ge_atTop (|R|+m))]
    with n hn hm h1 hbox
  intro i
  calc
    _ ≤ ∑ x : Grid (size n), 2*C*s n^m * (s n^2 * H (samplePoint (s n) (centered x))) :=
      sum_le_sum fun x _ => restored_diff_bound h.box hC (hp _) h1 hbox hm i (hb _ _ (hp _)) x
    _ = 2*C*s n^m * gridMass (size n) (s n) H := by rw [← mul_sum, ← mul_sum, gridMass]
    _ ≤ 2*C*s n^m * D := mul_le_mul_of_nonneg_left hn (by have := hp n; positivity)
    _ = _ := by ring

end Kawasaki
