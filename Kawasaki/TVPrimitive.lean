import Kawasaki.PathInvariance
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Total variation on a left half-line, including measurability of the
supremum over all real partitions. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
variable {Ω : Type} [MeasurableSpace Ω] {T t a b : ℝ} {f g : ℝ → ℝ}

def cumul (T : ℝ) (f : ℝ → ℝ) (t : ℝ) := ∫ s in Set.Iic (min t T), f s

theorem cumul_diff (hf : IntegrableOn f (Set.Iic T)) (hab : a ≤ b) (hb : b ≤ T) :
    cumul T f b - cumul T f a = ∫ s in Set.Ioc a b, f s := by
  rw [cumul,cumul,min_eq_left hb,min_eq_left (hab.trans hb),
    intervalIntegral.integral_Iic_sub_Iic (hf.mono_set (Set.Iic_subset_Iic.mpr (hab.trans hb)))
      (hf.mono_set (Set.Iic_subset_Iic.mpr hb)), intervalIntegral.integral_of_le hab]

theorem cumul_cont (hf : IntegrableOn f (Set.Iic T)) : Continuous (cumul T f) := by
  let g := (Set.Iic T).indicator f
  have hi : Integrable g := hf.integrable_indicator measurableSet_Iic
  have he (t : ℝ) : cumul T f t = (∫ s in 0..t, g s) + ∫ s in Set.Iic (0:ℝ), g s := by
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn,sub_add_cancel,
      show g = (Set.Iic T).indicator f from rfl,setIntegral_indicator measurableSet_Iic,
      Set.Iic_inter_Iic]
    rfl
  rw [funext he]
  exact (intervalIntegral.continuous_primitive (fun a b => hi.intervalIntegrable) _).add
    continuous_const

theorem cumul_variation (hf : IntegrableOn f (Set.Iic T)) :
    eVariationOn (cumul T f) (Set.Iic T) ≤ ENNReal.ofReal (∫ s in Set.Iic T, |f s|) := by
  let h := fun t => |f t|
  have hh : IntegrableOn h (Set.Iic T) := hf.abs
  apply iSup_le
  rintro ⟨n,u,hu,hs⟩
  simp only [edist_dist,Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ range n, (cumul T h (u (i+1))-cumul T h (u i)) := by
      apply sum_le_sum
      intro i _
      rw [cumul_diff hf (hu (Nat.le_succ i)) (hs _),cumul_diff hh (hu (Nat.le_succ i)) (hs _)]
      exact abs_integral_le_integral_abs
    _ ≤ _ := by
      rw [sum_range_sub (fun i => cumul T h (u i))]
      refine (sub_le_self _ (integral_nonneg fun _ => abs_nonneg _)).trans ?_
      exact setIntegral_mono_set hh (ae_of_all _ fun _ => abs_nonneg _)
        (Filter.Eventually.of_forall (Set.Iic_subset_Iic.mpr (min_le_right _ _)))

theorem cumul_sub (hf : IntegrableOn f (Set.Iic T)) (hg : IntegrableOn g (Set.Iic T)) :
    cumul T (f-g) = cumul T f - cumul T g := by
  funext t
  exact integral_sub (hf.mono_set (Set.Iic_subset_Iic.mpr (min_le_right t T)))
    (hg.mono_set (Set.Iic_subset_Iic.mpr (min_le_right t T)))

theorem tv_measurable {F : Ω → ℝ → ℝ} (hc : ∀ w, Continuous (F w))
    (hm : ∀ t, Measurable (fun w => F w t)) (T : ℝ) :
    Measurable (fun w => (eVariationOn (F w) (Set.Iic T)).toReal) := by
  letI : MeasurableSpace C(ℝ,ℝ) := borel _
  haveI : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
  have he : MeasurableEmbedding (fun y : C(ℝ,ℝ) => fun i => y (TopologicalSpace.denseSeq ℝ i)) := by
    refine coordinate_embedding (fun _ => (continuous_eval_const _).measurable) ?_
    intro x y h
    exact DFunLike.coe_injective ((TopologicalSpace.denseRange_denseSeq _).equalizer
      x.continuous y.continuous h)
  let G w : C(ℝ,ℝ) := ⟨F w,hc w⟩
  have hg : Measurable G := he.measurable_comp_iff.mp (measurable_pi_lambda _ fun _ => hm _)
  have hl : LowerSemicontinuous (fun y : C(ℝ,ℝ) => eVariationOn y (Set.Iic T)) := by
    apply lowerSemicontinuous_iSup
    intro p
    exact (continuous_finset_sum _ fun _ =>
      fun _ => (continuous_eval_const _).edist (continuous_eval_const _)).lowerSemicontinuous
  exact (hl.measurable.comp hg).ennreal_toReal

end Kawasaki.Auxiliary
