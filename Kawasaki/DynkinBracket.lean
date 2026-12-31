import Kawasaki.FutureCross

/-! §2 (e:jumpcov). For every pair of observables, the product of the
Dynkin martingales minus the integrated rate of joint jumps is a
martingale. This argument uses no stochastic-calculus axiom. -/
open MeasureTheory Filter
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}

def compensator (J : JumpSystem S B) (X : ℝ → Ω → S) (f g : S → ℝ) (a t : ℝ) :=
  occupation X (J.bracket f g) a (max a t)

def covResidual (J : JumpSystem S B) (X : ℝ → Ω → S) (f g : S → ℝ) (a t : ℝ) :=
  J.dynkin X f a t * J.dynkin X g a t - J.compensator X f g a t

theorem covResidual_zero {s a : ℝ} (J : JumpSystem S B) (X : ℝ → Ω → S) (f g : S → ℝ)
    (h : s ≤ a) : J.covResidual X f g a s = 0 := by
  funext w
  rcases h.eq_or_lt with rfl|h
  · simp [covResidual,compensator,occupation]
  · simp [covResidual,compensator,occupation,dynkin,max_eq_left h.le,h.not_ge]

private def Centered (μ : Measure Ω) (A : Set Ω) (f : Ω → ℝ) :=
  Integrable f μ ∧ (∫ w in A, f w ∂μ) = 0

private theorem Centered.sub {A : Set Ω} {f g : Ω → ℝ} (hf : Centered μ A f)
    (hg : Centered μ A g) : Centered μ A (f-g) :=
  ⟨hf.1.sub hg.1,by rw [integral_sub' hf.1.integrableOn hg.1.integrableOn,hf.2,hg.2,sub_zero]⟩

private theorem Centered.add {A : Set Ω} {f g : Ω → ℝ} (hf : Centered μ A f)
    (hg : Centered μ A g) : Centered μ A (f+g) :=
  ⟨hf.1.add hg.1,by rw [integral_add' hf.1.integrableOn hg.1.integrableOn,hf.2,hg.2,add_zero]⟩

namespace Chain
variable (h : Chain ℓ μ X) (f g : S → ℝ) {a s t : ℝ}
include h

theorem compensator_adapted (a : ℝ) : StronglyAdapted h.past (J.compensator X f g a) := by
  intro t
  rw [compensator]
  rcases le_total a t with ha|ha
  · rw [max_eq_right ha]
    exact h.occupation_adapted _ _ _ ha
  · rw [max_eq_left ha,show occupation X (J.bracket f g) a a = (fun _ => 0) by
      funext w; simp [occupation]]
    exact stronglyMeasurable_const

theorem compensator_cont (a : ℝ) (w : Ω) :
    Continuous (fun t => J.compensator X f g a t w) :=
  (h.continuous_occupation (J.bracket f g) a w).comp (continuous_const.max continuous_id)

theorem covResidual_increment (has : a ≤ s) (hst : s ≤ t) :
    J.covResidual X f g a t - J.covResidual X f g a s =
      J.covResidual X f g s t + J.dynkin X f a s * J.dynkin X g s t +
        J.dynkin X g a s * J.dynkin X f s t := by
  funext w
  simp only [covResidual,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,compensator,
    max_eq_right has,max_eq_right (has.trans hst),max_eq_right hst]
  rw [← h.occupation_add _ a s t w,← h.dynkin_increment f has hst w,
    ← h.dynkin_increment g has hst w]
  ring

variable [IsProbabilityMeasure μ]
theorem covResidual_int (a t : ℝ) : Integrable (J.covResidual X f g a t) μ :=
  ((h.dynkin_lp f a t 2).integrable_mul (h.dynkin_lp g a t 2)).sub
    (h.occupation_integrable _ _ _)

private theorem center_mul (hr : ℓ.Runs s) (hst : s ≤ t)
    {A : Set Ω} (ha : MeasurableSet[h.past s] A)
    {U : Ω → ℝ} (hu : StronglyMeasurable[h.past s] U) (hi : MemLp U 2 μ) :
    Centered μ A (U*J.dynkin X f s t) :=
  ⟨hi.integrable_mul (h.dynkin_lp f s t 2),h.dynkin_orthogonal f hr hst ha hu hi⟩

private theorem center_cross (hr : ℓ.Runs s) (hst : s ≤ t)
    {A : Set Ω} (ha : MeasurableSet[h.past s] A) :
    Centered μ A (J.futureCross X f g s t) :=
  ⟨h.futureCross_int f g hst,h.futureCross_zero f g hr hst ha⟩

private theorem center_cov (hr : ℓ.Runs s) (hst : s ≤ t)
    {A : Set Ω} (ha : MeasurableSet[h.past s] A) : Centered μ A (J.covResidual X f g s t) := by
  have h0 : Centered μ A (J.dynkin X (f*g) s t) :=
    ⟨h.dynkin_int _ _ _,h.dynkin_centered _ hr hst ha⟩
  have hf := h.center_mul g hr hst ha (h.adapted_eval (le_refl s) f).stronglyMeasurable
    (h.eval_lp f s)
  have hg := h.center_mul f hr hst ha (h.adapted_eval (le_refl s) g).stronglyMeasurable
    (h.eval_lp g s)
  have hh := (((h0.sub hf).sub hg).sub (h.center_cross f g hr hst ha)).sub
    (h.center_cross g f hr hst ha)
  convert hh using 1
  funext w
  simp only [covResidual,compensator,max_eq_right hst,Pi.mul_apply,Pi.sub_apply]
  exact h.dynkin_product f g hst w

theorem covResidual_set (hr : ℓ.Runs a) (hst : s ≤ t)
    {A : Set Ω} (ha : MeasurableSet[h.past s] A) :
    ∫ w in A, J.covResidual X f g a s w ∂μ = ∫ w in A, J.covResidual X f g a t w ∂μ := by
  rcases le_total a s with has|has
  · have h1 := h.center_mul g (hr.later has) hst ha ((h.dynkin_adapted f a) s)
      (h.dynkin_lp f a s 2)
    have h2 := h.center_mul f (hr.later has) hst ha ((h.dynkin_adapted g a) s)
      (h.dynkin_lp g a s 2)
    have he := (((h.center_cov f g (hr.later has) hst ha).add h1).add h2).2
    rw [← h.covResidual_increment f g has hst,
      integral_sub' (h.covResidual_int _ _ _ _).integrableOn
        (h.covResidual_int _ _ _ _).integrableOn] at he
    exact (sub_eq_zero.mp he).symm
  · rw [covResidual_zero _ _ _ _ has]
    rcases le_total a t with hat|hat
    · rw [(h.center_cov f g hr hat (h.past.mono has _ ha)).2]
      simp
    · rw [covResidual_zero _ _ _ _ hat]

theorem product_martingale (hr : ℓ.Runs a) :
    Martingale (J.covResidual X f g a) h.past μ := by
  have had : StronglyAdapted h.past (J.covResidual X f g a) := fun t =>
    (((h.dynkin_adapted f a) t).mul ((h.dynkin_adapted g a) t)).sub
      ((h.compensator_adapted f g a) t)
  refine ⟨had,fun s t hst => ?_⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq (h.past.le s) (h.covResidual_int f g a t)
    (fun _ _ _ => (h.covResidual_int f g a s).integrableOn)
    (fun _ ha _ => h.covResidual_set f g hr hst ha) (had s).aestronglyMeasurable).symm

end Chain
end Kawasaki.JumpSystem
