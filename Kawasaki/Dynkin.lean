import Kawasaki.Occupation

/-! §2. Dynkin martingales for finite-state processes. The process
started at a deterministic time a is extended by zero before a. -/
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}

def dynkin (J : JumpSystem S B) (X : ℝ → Ω → S) (f : S → ℝ) (a t : ℝ) (w : Ω) :=
  if a ≤ t then f (X t w)-f (X a w)-occupation X (J.L f) a t w else 0

theorem dynkin_of_le {a t : ℝ} (hat : a ≤ t) (J : JumpSystem S B) (X : ℝ → Ω → S)
    (f : S → ℝ) (w : Ω) :
    J.dynkin X f a t w = f (X t w)-f (X a w)-occupation X (J.L f) a t w :=
  if_pos hat

@[simp] theorem dynkin_start (J : JumpSystem S B) (X : ℝ → Ω → S)
    (f : S → ℝ) (a : ℝ) (w : Ω) : J.dynkin X f a a w = 0 := by simp [dynkin,occupation]

theorem dynkin_bound (J : JumpSystem S B) (X : ℝ → Ω → S) (f : S → ℝ)
    (a t : ℝ) (w : Ω) : ‖J.dynkin X f a t w‖ ≤ 2*‖f‖+‖J.L f‖ * |t-a| := by
  unfold dynkin
  split
  · apply (norm_sub_le _ _).trans
    exact add_le_add ((norm_sub_le _ _).trans (by
      linarith [norm_le_pi_norm f (X t w),norm_le_pi_norm f (X a w)])) (occupation_bound _ _ _ _ _)
  · rw [norm_zero]; positivity

namespace Chain
variable (h : Chain ℓ μ X) (f : S → ℝ) {a s t : ℝ}
include h

theorem dynkin_increment (has : a ≤ s) (hst : s ≤ t) (w : Ω) :
    J.dynkin X f a t w - J.dynkin X f a s w = J.dynkin X f s t w := by
  rw [dynkin_of_le (has.trans hst),dynkin_of_le has,dynkin_of_le hst,← h.occupation_add _ a s t]
  ring

theorem dynkin_adapted (a : ℝ) : StronglyAdapted h.past (J.dynkin X f a) := by
  intro r
  unfold dynkin
  by_cases hr : a ≤ r
  · simp only [if_pos hr]
    exact (((h.adapted_eval (le_refl r) f).stronglyMeasurable.sub
      (h.adapted_eval hr f).stronglyMeasurable).sub (h.occupation_adapted (J.L f) a r hr))
  · simp only [if_neg hr]
    exact stronglyMeasurable_const

variable [IsProbabilityMeasure μ]
theorem dynkin_lp (a t : ℝ) (p : ℝ≥0∞) : MemLp (J.dynkin X f a t) p μ :=
  MemLp.of_bound (((h.dynkin_adapted f a) t).mono (h.past.le t)).aestronglyMeasurable
    _ (Eventually.of_forall fun w => dynkin_bound J X f a t w)

theorem dynkin_int (a t : ℝ) : Integrable (J.dynkin X f a t) μ :=
  memLp_one_iff_integrable.mp (h.dynkin_lp f a t 1)

theorem occupation_conditional (hr : ℓ.Runs s) (hst : s ≤ t)
    {A : Set Ω} (ha : MeasurableSet[h.past s] A) :
    ∫ w in A, occupation X f s t w ∂μ =
      ∫ w in A, (∫ r in s..t, J.P (r-s) f (X s w)) ∂μ := by
  rw [h.occupation_swap f s t A hst,h.P_swap f s t A hst,
    intervalIntegral.integral_of_le hst,intervalIntegral.integral_of_le hst]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hx
  have he := h.markov_set hx.1.le ha f
  rw [hr r hx.1.le,hr s le_rfl] at he
  exact he

theorem dynkin_centered (hr : ℓ.Runs s) (hst : s ≤ t)
    {A : Set Ω} (ha : MeasurableSet[h.past s] A) :
    ∫ w in A, J.dynkin X f s t w ∂μ = 0 := by
  have he := h.markov_set hst ha f
  rw [hr t hst,hr s le_rfl] at he
  have hf := (h.integrable_eval t f).integrableOn (s := A)
  have hg := (h.integrable_eval s f).integrableOn (s := A)
  have hv (w : Ω) :
      (∫ r in s..t, J.P (r-s) (J.L f) (X s w)) = J.P (t-s) f (X s w)-f (X s w) := by
    rw [intervalIntegral.integral_comp_sub_right (fun u => J.P u (J.L f) (X s w)) s,
      J.P_integral,sub_self,P_zero_apply]
  simp only [dynkin,if_pos hst]
  rw [integral_sub (f := fun w => f (X t w) - f (X s w)) (hf.sub hg)
    (h.occupation_integrable (J.L f) s t).integrableOn,
    integral_sub hf hg,he,h.occupation_conditional (J.L f) hr hst ha]
  simp only [hv]
  rw [integral_sub (h.integrable_eval s _).integrableOn hg,sub_self]

theorem dynkin_set (hr : ℓ.Runs a) (hst : s ≤ t)
    {A : Set Ω} (ha : MeasurableSet[h.past s] A) :
    ∫ w in A, J.dynkin X f a s w ∂μ = ∫ w in A, J.dynkin X f a t w ∂μ := by
  by_cases has : a ≤ s
  · have he := h.dynkin_centered f (hr.later has) hst ha
    simp_rw [← h.dynkin_increment f has hst] at he
    rw [integral_sub (h.dynkin_int _ _ _).integrableOn (h.dynkin_int _ _ _).integrableOn] at he
    exact (sub_eq_zero.mp he).symm
  · by_cases hat : a ≤ t
    · rw [h.dynkin_centered f hr hat (h.past.mono (le_of_not_ge has) _ ha)]
      simp [dynkin,has]
    · simp [dynkin,hat,has]

theorem dynkin_martingale (hr : ℓ.Runs a) :
    Martingale (J.dynkin X f a) h.past μ ∧ ∀ t, MemLp (J.dynkin X f a t) 2 μ := by
  refine ⟨⟨h.dynkin_adapted f a,fun s t hst => ?_⟩,fun t => h.dynkin_lp f a t 2⟩
  exact (ae_eq_condExp_of_forall_setIntegral_eq (h.past.le s) (h.dynkin_int f a t)
    (fun _ _ _ => (h.dynkin_int f a s).integrableOn)
    (fun _ ha _ => h.dynkin_set f hr hst ha)
    ((h.dynkin_adapted f a) s).aestronglyMeasurable).symm

end Chain
end Kawasaki.JumpSystem
