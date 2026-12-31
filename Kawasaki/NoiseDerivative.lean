import Kawasaki.NoiseCorrection

/-! The row derivative of each moment is minus the average of the
jump correction. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}

namespace Steady
variable (h : Steady K β θ Q δ m P)
include h

theorem derivative_eq (hm : |(m:ℝ)/Fintype.card (Grid N)| < 1)
    (hu : ∑ x, u x = 0) {φ d : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hd : Continuous d) (he : ∀ x, HasDerivAt φ (d x) x) :
    derivative P K δ d u (relax K Q θ u) =
      -(∫ w, correction K β Q (loading K δ u) w.1 (project K δ u w) φ (d (project K δ u w)) ∂P) := by
  have ha := h.scalar hm hu hφ hd he
  erw [integral_add (h.int ((hd.comp (project_cont K δ u)).mul (project_cont K δ _)))
    (h.int (correction_cont K β Q δ _ u hφ.continuous hd))] at ha
  exact eq_neg_of_add_eq_zero_left ha

theorem exponential_derivative (hm : |(m:ℝ)/Fintype.card (Grid N)| ≤ 1/2)
    (hβ : |β| ≤ 2) (hd : 0 < δ) (hQ : Q = Fintype.card (Grid N)*δ^2)
    (hu : ∑ x, u x = 0) (hv : ∀ i, |loading K δ u i| ≤ 1/4) :
    -(mgfCost*energy (K.apply u) * moment P K δ exp u) ≤
      derivative P K δ exp u (relax K Q θ u) := by
  have hq : 0 ≤ Q := by rw [hQ]; positivity
  rw [h.derivative_eq (by linarith) hu (φ := exp) (by fun_prop) continuous_exp
    Real.hasDerivAt_exp,neg_le_neg_iff,moment,← integral_const_mul]
  refine integral_mono_ae (h.int (correction_cont _ _ _ _ _ _ continuous_exp continuous_exp))
    ((h.int (continuous_exp.comp (project_cont K δ _))).const_mul _) ?_
  filter_upwards [h.small hm] with w hw
  exact (correction_exp K β hq w.1 hv _).trans (mul_le_mul_of_nonneg_right
    (bracket_bound K hβ hw hd hQ u) (exp_pos _).le)

theorem exp_pos (u : Grid N → ℝ) : 0 < moment P K δ exp u := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
    (h.int (continuous_exp.comp (project_cont K δ u)))).mpr
  simp [Function.support,Real.exp_ne_zero]

end Steady

theorem project_zero (K : Kac (Grid N)) (δ : ℝ) (w : State N) :
    project K δ 0 w = 0 := by simp [project,evaluate]

theorem zero_covariance (K : Kac (Grid N)) (Q θ : ℝ) : covariance K Q θ 0 = 0 := by
  simp [covariance,Chaos.intensity,Chaos.symbol]

theorem zero_energy (N : ℕ) : energy (N := N) 0 = 0 := by simp [energy_eq]

end Kawasaki.Auxiliary
