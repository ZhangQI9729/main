import Kawasaki.ControlMeasure

/-! Domination by Υ, followed by the mixed norm estimate. -/
open MeasureTheory Real Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω I : Type} [Fintype S] [Fintype B] [Fintype I]
    {J : JumpSystem S B} {ℓ : J.Schedule} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℝ → Ω → S} {F G : Marked Ω I}
    [MeasurableSpace I] [MeasurableSingletonClass I] {a b C L p r q : ℝ}

def Dominates (J : JumpSystem S B) (X : ℝ → Ω → S) (μ : Measure Ω)
    (label : S → S → I) (a b L : ℝ) : Prop :=
  ∀ᵐ w ∂μ, ∀ t ∈ Set.Ioc a b, ∀ i, J.intensity label (X t w) i ≤ L

namespace Chain
variable (h : Chain ℓ μ X) (label : S → S → I)
    (hg : PredictableMark h.past a G) (hb : MarkBound G C) (hL : 0 ≤ L)
    (hd : J.Dominates X μ label a b L)
include hg hb hL hd

theorem control_upper [IsFiniteMeasure μ] (hn : ∀ t w i, 0 ≤ G t w i) :
    ∀ᵐ w ∂μ, J.compensating X label G a b w ≤ ∫ d, markValue a G w d ∂control I a b L := by
  filter_upwards [hd] with w hw
  have hm : Measurable (markValue a G w) := hg.joint.of_uncurry_left
  rw [control_integral hL hm (fun _ => hb _ _ _)]
  have hi (i : I) : IntegrableOn (fun t => L * markValue a G w (i,t)) (Set.Ioc a b) :=
    (Integrable.of_bound ((hg i).time w).aestronglyMeasurable C (ae_of_all _ fun t => by
      rw [norm_eq_abs]; exact hb _ _ _)).const_mul L
  apply integral_mono_ae (h.charge_integrable label hg hb.envelope le_rfl w)
    (integrable_finset_sum _ fun i _ => hi i)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  apply sum_le_sum
  intro i _
  simp only [markValue,max_eq_right ht.1.le]
  exact mul_le_mul_of_nonneg_right (hw t ht i) (hn _ _ _)

theorem power_control [IsFiniteMeasure μ]
    (he : MarkLp μ a b L F p) (hle : ∀ t w i, |G t w i| ≤ |F t w i|)
    (hr : 0 ≤ r) (hq : 1 ≤ q) (hp : r*q = p)
    (hi : Integrable (fun d => markMoment μ a F p d ^ q⁻¹) (control I a b L)) :
    (∫ w, J.compensating X label (powerMark r G) a b w ^ q ∂μ) ≤
      (∫ d, markMoment μ a F p d ^ q⁻¹ ∂control I a b L)^q := by
  let Y := markValue a (powerMark r G)
  have hm : Measurable (Function.uncurry Y) := (hg.power r).joint
  have hy (w d) : 0 ≤ Y w d := rpow_nonneg (abs_nonneg _) _
  have hk (w d) : Y w d ≤ C^r := (le_abs_self _).trans (hb.power hr _ _ _)
  have hq0 : 0 ≤ q := by linarith
  have hu : ∀ᵐ d ∂control I a b L, (∫ w, (Y w d)^q ∂μ)^q⁻¹ ≤
      markMoment μ a F p d ^ q⁻¹ := by
    filter_upwards [Integrable.prod_left_ae he] with d hd'
    apply rpow_le_rpow (integral_nonneg fun w => rpow_nonneg (hy w d) _)
      (integral_mono_of_nonneg (ae_of_all _ fun w => rpow_nonneg (hy w d) _) hd' ?_) (by positivity)
    filter_upwards with w
    change (|markValue a G w d|^r)^q ≤ |markValue a F w d|^p
    rw [← rpow_mul (abs_nonneg _),hp]
    exact rpow_le_rpow (abs_nonneg _) (hle _ _ _) (hp ▸ mul_nonneg hr hq0)
  have ht := mixed_integral hm hy hk hi hq hu
  have hv := h.control_upper label (hg.power r) (hb.power hr) hL hd
    (fun _ _ _ => rpow_nonneg (abs_nonneg _) _)
  have hn (w : Ω) : 0 ≤ J.compensating X label (powerMark r G) a b w :=
    integral_nonneg fun t => sum_nonneg fun i _ => mul_nonneg (intensity_nonneg _ _ _ _)
      (rpow_nonneg (abs_nonneg _) _)
  have hiY : Integrable (fun w => (∫ d, Y w d ∂control I a b L)^q) μ := by
    refine Integrable.of_bound (hm.stronglyMeasurable.integral_prod_right.measurable.pow_const q
      |>.aestronglyMeasurable) ((∫ _ : I × ℝ, C^r ∂control I a b L)^q) (ae_of_all _ fun w => ?_)
    have ht' : 0 ≤ ∫ d, Y w d ∂control I a b L := integral_nonneg (hy w)
    rw [Real.norm_of_nonneg (rpow_nonneg ht' _)]
    exact rpow_le_rpow ht' (integral_mono_of_nonneg (ae_of_all _ (hy w))
      (integrable_const _) (ae_of_all _ (hk w))) hq0
  exact le_trans (integral_mono_of_nonneg (ae_of_all _ fun w => rpow_nonneg (hn w) _) hiY
    (hv.mono fun w hw => rpow_le_rpow (hn w) hw hq0)) ht

end Chain
end Kawasaki.JumpSystem
