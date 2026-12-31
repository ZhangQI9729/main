import Kawasaki.OccupationProduct
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Orthogonality to past multipliers. Fubini applied to the as-yet
unobserved martingale increment gives the centered cross terms. -/
open MeasureTheory Filter
noncomputable section
namespace Kawasaki.JumpSystem.Chain
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    (h : Chain ℓ μ X) (f g : S → ℝ) {a s t : ℝ}
include h

theorem occupation_joint (t : ℝ) :
    Measurable (fun p : Ω × ℝ => occupation X f t p.2 p.1) := by
  have he := measurable_uncurry_of_continuous_of_measurable
    (u := fun r => occupation X f t r) (fun w => h.continuous_occupation f t w)
    (fun r => h.occupation_measurable f t r)
  exact he.comp measurable_swap

theorem dynkin_lower_joint (t : ℝ) :
    Measurable (fun p : Ω × ℝ => J.dynkin X f p.2 t p.1) := by
  have he : ∀ w r, occupation X (J.L f) r t w = -occupation X (J.L f) t r w :=
    fun w r => intervalIntegral.integral_symm t r
  simp only [dynkin,he]
  exact Measurable.ite (measurableSet_le measurable_snd measurable_const)
    ((((h.measurable_eval t f).comp measurable_fst).sub (h.joint f)).sub
      (h.occupation_joint (J.L f) t).neg) measurable_const

theorem cross_product_integrable (ν : Measure Ω) [IsFiniteMeasure ν] (s t : ℝ) :
    Integrable (fun p : Ω × ℝ => J.L f (X p.2 p.1)*J.dynkin X g p.2 t p.1)
      (ν.prod (volume.restrict (Set.Ioc s t))) := by
  apply Integrable.of_bound
    ((h.joint (J.L f)).mul (h.dynkin_lower_joint g t)).aestronglyMeasurable
    (‖J.L f‖*(2*‖g‖+‖J.L g‖ * |t-s|))
  have hr : ∀ᵐ p ∂(ν.prod (volume.restrict (Set.Ioc s t))), p.2 ∈ Set.Ioc s t :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hr] with p hp
  rw [norm_mul]
  apply mul_le_mul (norm_le_pi_norm _ _) _ (norm_nonneg _) (norm_nonneg _)
  apply (dynkin_bound _ _ _ _ _ _).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [abs_of_nonneg (sub_nonneg.mpr hp.2),abs_of_nonneg (sub_nonneg.mpr (hp.1.le.trans hp.2))]
  exact sub_le_sub_left hp.1.le _

variable [IsProbabilityMeasure μ]

theorem eval_lp (s : ℝ) : MemLp (fun w => f (X s w)) 2 μ :=
  MemLp.of_bound (h.measurable_eval s f).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun w => norm_le_pi_norm f (X s w))

theorem dynkin_orthogonal (hr : ℓ.Runs s) (hst : s ≤ t)
    {A : Set Ω} (ha : MeasurableSet[h.past s] A)
    {U : Ω → ℝ} (hu : StronglyMeasurable[h.past s] U) (hi : MemLp U 2 μ) :
    ∫ w in A, U w*J.dynkin X f s t w ∂μ = 0 := by
  have hd := (h.dynkin_martingale f hr).1.condExp_ae_eq hst
  have hp := hi.integrable_mul (h.dynkin_lp f s t 2)
  have he := condExp_mul_of_stronglyMeasurable_left hu hp (h.dynkin_int f s t)
  have hz : μ[U * J.dynkin X f s t | h.past s] =ᵐ[μ] 0 := by
    filter_upwards [he,hd] with w hw hw'
    rw [hw,Pi.mul_apply,hw',dynkin_start,mul_zero,Pi.zero_apply]
  change (∫ w in A, (U * J.dynkin X f s t) w ∂μ) = 0
  rw [← setIntegral_condExp (h.past.le s) hp ha,
    integral_congr_ae (ae_restrict_of_ae hz)]
  simp

theorem futureCross_int (hst : s ≤ t) : Integrable (J.futureCross X f g s t) μ := by
  unfold futureCross
  simp only [intervalIntegral.integral_of_le hst]
  exact (h.cross_product_integrable f g μ s t).integral_prod_left

theorem futureCross_zero (hr : ℓ.Runs s) (hst : s ≤ t)
    {A : Set Ω} (ha : MeasurableSet[h.past s] A) :
    ∫ w in A, J.futureCross X f g s t w ∂μ = 0 := by
  simp only [futureCross,intervalIntegral.integral_of_le hst]
  rw [integral_integral_swap (f := fun w r => J.L f (X r w)*J.dynkin X g r t w)
    (h.cross_product_integrable f g (μ.restrict A) s t)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r hr'
  exact h.dynkin_orthogonal g (hr.later hr'.1.le) hr'.2
    (h.past.mono hr'.1.le _ ha)
    (h.adapted_eval (le_refl r) (J.L f)).stronglyMeasurable (h.eval_lp (J.L f) r)

end Kawasaki.JumpSystem.Chain
