import Kawasaki.EnergyFeedback

/-! Weighted estimates for comparisons between different feedback meshes. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Energy
open Comparison
variable {T t s r D R L B ε : ℝ} {b c : ℝ → Phase}
    {f u : ℕ → ℝ → Phase} {m n j : ℕ}

def scaleAt (D t : ℝ) := exp (32*D*t)

theorem scale_pos (D t : ℝ) : 0 < scaleAt D t := exp_pos _
theorem scale_one (hD : 0 < D) (ht : 0 ≤ t) : 1 ≤ scaleAt D t :=
  Real.one_le_exp (by positivity)

theorem scale_mono (hD : 0 < D) : Monotone (scaleAt D) :=
  fun _ _ h => exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))

theorem scale_integral (hD : 0 < D) (ht : 0 ≤ t) (B : ℝ) :
    D * (∫ s, (B*scaleAt D s)^2 ∂timeLaw t) ≤ (B/8*scaleAt D t)^2 := by
  have he (s : ℝ) : (B*scaleAt D s)^2 = B^2*exp (64*D*s) := by
    rw [mul_pow,scaleAt,sq (exp _),← exp_add]; ring_nf
  simp_rw [he]
  rw [timeLaw,integral_const_mul,← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_mul_left exp (by positivity : 64*D ≠ 0),
    integral_exp,mul_zero,exp_zero,smul_eq_mul,mul_pow (B/8),scaleAt,sq (exp _),← exp_add,
    show 32*D*t+32*D*t = 64*D*t by ring]
  field_simp
  nlinarith [sq_nonneg B]

theorem scale_action (hD : 0 < D) (ht : t ∈ Icc 0 T) (hb : MemLp b 2 (timeLaw T))
    (hd : ∀ r ∈ Ioc 0 T, ‖b r‖ ≤ B*scaleAt D r) :
    D * action t b ≤ (B/8*scaleAt D t)^2 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hD.le) (scale_integral hD ht.1 B)
  have hi : Continuous (fun s => (B*scaleAt D s)^2) := by unfold scaleAt; fun_prop
  apply integral_mono_ae (action_int (hb.mono_measure (time_le ht.2))) (time_int hi t)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact pow_le_pow_left₀ (norm_nonneg _) (hd r (Ioc_subset_Ioc_right ht.2 hr)) _

structure Delayed (T D R : ℝ) (u f : ℕ → ℝ → Phase) : Prop where
  pos : 0 < D
  bound : ∀ n t, ‖u n t‖ ≤ R
  lp : ∀ n, MemLp (u n) 2 (timeLaw T)
  cont : ∀ n, Continuous (f n)
  delay : ∀ n t, t ∈ Ioc 0 T → ∃ r ∈ Icc 0 t, t-r ≤ 2*mesh n ∧ ‖u n t - f n r‖ ≤ 2*mesh n
  stable : ∀ n m t, t ∈ Icc 0 T → ‖f n t - f m t‖^2 ≤ D * action t (u n - u m)

def Band (T D B : ℝ) (u : ℕ → ℝ → Phase) :=
  ∃ j : ℕ, ∀ n ≥ j, ∀ m ≥ j, ∀ t ∈ Ioc 0 T, ‖u n t - u m t‖ ≤ B*scaleAt D t

end Kawasaki.Energy

