import Kawasaki.MarkRate
import Kawasaki.MixedIntegral

/-! The deterministic measure Υ for a common upper bound on each
mark intensity. Integration is restricted to (a,b]. -/
open MeasureTheory Real Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {Ω I : Type} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ m}
    {μ : Measure Ω} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {F : Marked Ω I} {a b L p : ℝ}

def control (I : Type) [MeasurableSpace I] (a b L : ℝ) : Measure (I × ℝ) :=
  L.toNNReal • (Measure.count.prod (volume.restrict (Set.Ioc a b)))

omit [MeasurableSingletonClass I] in
instance : IsFiniteMeasure (control I a b L) := by unfold control; infer_instance

def markValue (a : ℝ) (F : Marked Ω I) (w : Ω) (d : I × ℝ) :=
  F (max a d.2) w d.1

def markMoment (μ : Measure Ω) (a : ℝ) (F : Marked Ω I) (p : ℝ) (d : I × ℝ) :=
  ∫ w, |markValue a F w d|^p ∂μ

def MarkLp (μ : Measure Ω) (a b L : ℝ) (F : Marked Ω I) (p : ℝ) : Prop :=
  Integrable (fun z : Ω × (I × ℝ) => |markValue a F z.1 z.2|^p) (μ.prod (control I a b L))

theorem PredictableMark.joint (hf : PredictableMark 𝓕 a F) :
    Measurable (Function.uncurry (markValue a F)) := by
  have hm : Measurable (fun z : I × (Ω × ℝ) => F (max a z.2.2) z.2.1 z.1) :=
    measurable_from_prod_countable_right fun i => (hf i).joint
  exact hm.comp ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

omit [MeasurableSingletonClass I] [Fintype I] in
theorem control_eq : control I a b L = ENNReal.ofReal L •
    ((Measure.count (α:=I)).prod (volume.restrict (Set.Ioc a b))) := rfl

theorem control_integral (hL : 0 ≤ L) {G : I × ℝ → ℝ} (hm : Measurable G)
    {C : ℝ} (hb : ∀ d, |G d| ≤ C) :
    (∫ d, G d ∂control I a b L) = ∫ t in Set.Ioc a b, ∑ i, L * G (i,t) := by
  rw [control_eq,integral_smul_measure,ENNReal.toReal_ofReal hL,smul_eq_mul,
    integral_prod_symm _ (Integrable.of_bound hm.aestronglyMeasurable C
      (ae_of_all _ fun d => by rw [norm_eq_abs]; exact hb d)),← integral_const_mul]
  simp only [integral_count,mul_sum]

omit [MeasurableSingletonClass I] in
theorem MarkLp.moment [IsFiniteMeasure μ] (he : MarkLp μ a b L F p) :
    Integrable (markMoment μ a F p) (control I a b L) :=
  Integrable.integral_prod_right he

omit [MeasurableSingletonClass I] in
theorem MarkLp.mixed [IsFiniteMeasure μ] (he : MarkLp μ a b L F p) (hp : 2 ≤ p) :
    Integrable (fun d => markMoment μ a F p d ^ (2/p)) (control I a b L) := by
  have h0 : 0 < p := by linarith
  refine ((integrable_const (1:ℝ)).add he.moment).mono'
    ((he.moment.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable) (ae_of_all _ fun d => ?_)
  have ht : 0 ≤ markMoment μ a F p d := integral_nonneg fun w => by positivity
  rw [Real.norm_of_nonneg (rpow_nonneg ht _)]
  change _ ≤ 1 + markMoment μ a F p d
  rcases le_total (markMoment μ a F p d) 1 with h|h
  · exact le_add_of_le_of_nonneg (rpow_le_one ht h (by positivity)) ht
  exact le_add_of_nonneg_of_le zero_le_one ((rpow_le_rpow_of_exponent_le h
    (div_le_one_of_le₀ hp h0.le)).trans_eq (rpow_one _))

theorem MarkLp.sections [IsFiniteMeasure μ] (he : MarkLp μ a b L F p) (hp : 2 ≤ p)
    (hf : PredictableMark 𝓕 a F) (hL : 0 < L) :
    ∀ᵐ w ∂μ, ∀ i, IntegrableOn (fun t => F t w i) (Set.Ioc a b) := by
  have h0 : 0 < p := by linarith
  have hm := (hf.joint (I := I)).aestronglyMeasurable (μ := μ.prod (control I a b L))
  have h1 := (integrable_norm_rpow_iff hm (ENNReal.ofReal_ne_zero_iff.mpr h0)
    ENNReal.ofReal_ne_top).mp (by
      simp only [ENNReal.toReal_ofReal h0.le,norm_eq_abs]; exact he)
  have hi := h1.integrable (ENNReal.one_le_ofReal.mpr (by linarith))
  filter_upwards [hi.prod_right_ae] with w hw
  rw [control_eq,integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr hL)
    ENNReal.ofReal_ne_top] at hw
  intro i
  apply (Measure.ae_count_iff.mp hw.prod_right_ae i).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change F (max a t) w i = _
  rw [max_eq_right ht.1.le]

end Kawasaki.JumpSystem
