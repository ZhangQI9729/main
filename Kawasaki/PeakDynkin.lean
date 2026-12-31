import Kawasaki.Doob

/-! Maximal second moment for a stationary reversible jump system. -/
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    {p : S → ℝ} {a T : ℝ}

theorem Symmetric.mean_bracket (hsym : J.Symmetric p) (f : S → ℝ) :
    (∑ x, p x*J.bracket f f x) = -2 * ∑ x, p x*f x*J.L f x := by
  have hz := hsym (fun _ => 1) (f*f)
  simp only [L_const,Pi.zero_apply,mul_zero,sum_const_zero,mul_one] at hz
  simp only [bracket_eq, Pi.sub_apply, Pi.mul_apply, mul_sub, sum_sub_distrib, ← mul_assoc,hz]
  ring

namespace Chain
section Paths
variable (h : Chain ℓ μ X) (f : S → ℝ)
include h

theorem right_eval (t : ℝ) (w : Ω) :
    ContinuousWithinAt (fun r => f (X r w)) (Set.Ici t) t := by
  obtain ⟨u,hu,he⟩ := (h.regular w).1 t
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
  filter_upwards [Ico_mem_nhdsGE hu] with r hr
  exact congrArg f (he r hr.1 hr.2)

theorem dynkin_regular (a T : ℝ) : RegularOn (J.dynkin X f a) a T := by
  constructor
  · intro w r hr
    refine (((h.right_eval f r w).sub continuousWithinAt_const).sub
      (h.continuous_occupation (J.L f) a w).continuousWithinAt).congr_of_eventuallyEq ?_
      (dynkin_of_le hr.1 _ _ _ _)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact dynkin_of_le (hr.1.trans ht) _ _ _ _
  · intro w
    refine ⟨2*‖f‖ + ‖J.L f‖*(T-a),fun t ht => ?_⟩
    rw [← Real.norm_eq_abs]
    apply (J.dynkin_bound X f a t w).trans
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    gcongr; exact ht.2

theorem occupation_regular (a T : ℝ) : RegularOn (occupation X f a) a T := by
  refine ⟨fun w _ _ => (h.continuous_occupation f a w).continuousWithinAt,fun w =>
    ⟨‖f‖*(T-a),fun t ht => ?_⟩⟩
  rw [← Real.norm_eq_abs]
  apply (occupation_bound X f a t w).trans
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  gcongr; exact ht.2

theorem peak_occupation_lp [IsProbabilityMeasure μ] (ha : a ≤ T) :
    MemLp (peak (occupation X f a) a T) 2 μ := by
  have hr := h.occupation_regular f a T
  refine MemLp.of_bound (hr.measurable ha (fun r _ => h.occupation_measurable _ _ _)).aestronglyMeasurable
    (‖f‖*(T-a)) (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (hr.nonneg ha w)]
  apply peak_le ha
  intro t ht
  rw [← Real.norm_eq_abs]
  apply (occupation_bound X f a t w).trans
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
  gcongr; exact ht.2

variable [IsProbabilityMeasure μ]
theorem dynkin_second (hr : ℓ.Runs a) (ha : a ≤ T) :
    (∫ w, J.dynkin X f a T w ^ 2 ∂μ) = ∫ w, occupation X (J.bracket f f) a T w ∂μ := by
  have hz := h.covResidual_set f f hr ha MeasurableSet.univ
  rw [covResidual_zero _ _ _ _ le_rfl,setIntegral_univ,setIntegral_univ,show (0:Ω → ℝ) = (fun _ => 0) by rfl,integral_zero,
    covResidual,compensator,max_eq_right ha,integral_sub' ((h.dynkin_lp f a T 2).integrable_mul (h.dynkin_lp f a T 2))
      (h.occupation_integrable _ _ _)] at hz
  simpa only [sq,Pi.mul_apply] using (sub_eq_zero.mp hz.symm)

end Paths

variable [IsProbabilityMeasure μ] {hsym : J.Symmetric p}
    {hp : ∀ x, 0 ≤ p x} {h1 : ∑ x, p x = 1} (h : Chain (stationary hsym hp h1) μ X)
include h

theorem occupation_stationary (f : S → ℝ) (ha : a ≤ T) :
    (∫ w, occupation X f a T w ∂μ) = (T-a) * ∑ x, p x*f x := by
  have he := h.occupation_swap f a T Set.univ ha
  simp only [setIntegral_univ, fun r => h.marginal r f,stationary,intervalIntegral.integral_const,
    smul_eq_mul] at he
  exact he

theorem dynkin_variance (f : S → ℝ) (ha : a ≤ T) :
    (∫ w, J.dynkin X f a T w ^ 2 ∂μ) = 2*(T-a)*(-(∑ x, p x*f x*J.L f x)) := by
  rw [h.dynkin_second f (fun _ _ => rfl) ha,h.occupation_stationary _ ha,
    hsym.mean_bracket]
  ring

theorem peak_dynkin (f : S → ℝ) (ha : a ≤ T) :
    Integrable (fun w => peak (J.dynkin X f a) a T w ^ 2) μ ∧
    (∫ w, peak (J.dynkin X f a) a T w ^ 2 ∂μ) ≤ 32*(T-a)*(-(∑ x, p x*f x*J.L f x)) := by
  have hm := h.dynkin_martingale f (a := a) (fun _ _ => rfl)
  have he := doob_sq hm.1 (h.dynkin_regular _ _ _) ha (hm.2 T)
  rw [h.dynkin_variance _ ha] at he
  exact ⟨he.1,he.2.trans (le_of_eq (by ring))⟩

end Chain
end Kawasaki.JumpSystem
