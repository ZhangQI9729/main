import Kawasaki.Driven

/-! A random bounded terminal test measurable at the starting time.
The past is frozen during the finite-state transition. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    {p : S → ℝ} {hsym : J.Symmetric p} {hp : ∀ x, 0 ≤ p x} {h1 : ∑ x, p x = 1}
    {a s t : ℝ}

theorem semigroup_diff (J : JumpSystem S B) (f : S → ℝ) (x : S) (ht : 0 ≤ t) :
    |J.P t f x-f x| ≤ ‖J.L‖*‖f‖*t := by
  have he := J.P_integral 0 t f x
  rw [J.P_zero_apply] at he
  rw [← he,← Real.norm_eq_abs]
  apply le_trans (b := ‖J.L‖*‖f‖*|t-0|) _ (by rw [sub_zero,abs_of_nonneg ht])
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  rw [Set.uIoc_of_le ht] at hr
  rw [Real.norm_eq_abs]
  exact J.P_abs hr.1.le (fun i => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (J.L f) i).trans (J.L.le_opNorm f)) _

variable [IsProbabilityMeasure μ] (g : Chain (stationary hsym hp h1) μ X)

include g in
theorem Chain.frozen_scalar (ht : s ≤ t) (f : S → ℝ) {G : Ω → ℝ}
    (hm : Measurable[g.past s] G) (hi : Integrable (fun w => G w*f (X t w)) μ) :
    (∫ w, G w*f (X t w) ∂μ) = ∫ w, G w*J.P (t-s) f (X s w) ∂μ := by
  let H (w : Ω) := f (X t w)
  have he := condExp_mul_of_stronglyMeasurable_left hm.stronglyMeasurable hi
    (g.integrable_eval t f)
  have hx : μ[H | g.past s] =ᵐ[μ] (fun w => J.P (t-s) f (X s w)) := by
    simpa only [H,stationary,id_eq] using g.markov ht f
  change (∫ w, (G * H) w ∂μ) = _
  rw [← integral_condExp (g.past.le s)]
  apply integral_congr_ae
  filter_upwards [he,hx] with w hw hh
  change μ[G * H | g.past s] w = (G * μ[H | g.past s]) w at hw
  rw [hw,Pi.mul_apply,hh]

theorem Chain.frozen (ht : s ≤ t) {F : Ω → S → ℝ} {A : ℝ}
    (hm : Measurable[g.past s] F) (hb : ∀ w, ‖F w‖ ≤ A) :
    (∫ w, F w (X t w) ∂μ) = ∫ w, J.P (t-s) (F w) (X s w) ∂μ := by
  classical
  have he (w : Ω) (x : S) : F w x = ∑ i, F w i * point i x := by simp [point,mul_ite]
  have hv (w : Ω) (x : S) : J.P (t-s) (F w) x = ∑ i, F w i * J.P (t-s) (point i) x := by
    rw [← transition_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hf (i : S) : Measurable[g.past s] (fun w => F w i) :=
    (measurable_pi_apply i).comp hm
  have hi (i : S) (u : S → ℝ) (r : ℝ) : Integrable (fun w => F w i * u (X r w)) μ :=
    Integrable.of_bound (((hf i).mono (g.past.le s) le_rfl).mul
      (g.measurable_eval r u)).aestronglyMeasurable (A*‖u‖) (ae_of_all _ fun w => by
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm _ _).trans (hb w)) (norm_le_pi_norm u _)
          (norm_nonneg _) ((norm_nonneg _).trans (hb w)))
  conv_lhs => arg 2; ext w; rw [he]
  conv_rhs => arg 2; ext w; rw [hv]
  rw [integral_finset_sum _ (fun i _ => hi i (point i) t),
    integral_finset_sum _ (fun i _ => hi i (J.P (t-s) (point i)) s)]
  exact Finset.sum_congr rfl fun i _ => g.frozen_scalar ht _ (hf i) (hi i (point i) t)

end Kawasaki.JumpSystem
