import Kawasaki.AuxBDG
import Kawasaki.RowAmplitude

/-! Deterministic intensity control on the entire time interval up to the terminal observation. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {T a b L q C R : ℝ} {F : Marked Ω I}

def pastControl (I : Type) [MeasurableSpace I] (T L : ℝ) : Measure (I × ℝ) :=
  L.toNNReal • Measure.count.prod (volume.restrict (Set.Iic T))

omit [MeasurableSingletonClass I] in
instance : SigmaFinite (pastControl I T L) := by unfold pastControl; infer_instance

omit [MeasurableSingletonClass I] in
theorem control_restrict (hb : b ≤ T) (a L : ℝ) :
    control I a b L = (pastControl I T L).restrict (Set.univ ×ˢ Set.Ioc a b) := by
  have he : volume.restrict (Set.Ioc a b) =
      (volume.restrict (Set.Iic T)).restrict (Set.Ioc a b) := by
    rw [Measure.restrict_restrict measurableSet_Ioc,Set.inter_eq_left.mpr
      (fun _ h => h.2.trans hb)]
  rw [control,he,pastControl,Measure.restrict_smul,← Measure.prod_restrict,
    Measure.restrict_univ]

omit [MeasurableSingletonClass I] in
theorem control_le (hb : b ≤ T) (a L : ℝ) :
    control I a b L ≤ pastControl I T L := by
  rw [control_restrict hb]
  exact Measure.restrict_le_self

omit [MeasurableSingletonClass I] in
theorem ae_control (a b L : ℝ) : ∀ᵐ d ∂control I a b L, d.2 ∈ Set.Ioc a b := by
  rw [control_restrict (le_refl b)]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)] with d hd
  exact hd.2

theorem past_square {f : I × ℝ → ℝ} (hL : 0 < L) (hm : Measurable f)
    {g : ℝ → ℝ} (hi : IntegrableOn g (Set.Iic T))
    (he : ∀ t ≤ T, L * ∑ i, f (i,t)^2 = g t) :
    Integrable (fun d => f d ^ 2) (pastControl I T L) ∧
    (∫ d, f d ^ 2 ∂pastControl I T L) = ∫ t in Set.Iic T, g t := by
  have h : Integrable (fun d => f d ^ 2)
      (Measure.count.prod (volume.restrict (Set.Iic T))) := by
    refine (integrable_prod_iff' (hm.pow_const 2).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun _ => Integrable.of_finite, (hi.integrable.div_const L).congr ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    simp only [integral_count,norm_eq_abs,abs_pow,sq_abs,← he t ht]
    field_simp
  refine ⟨h.smul_measure_nnreal,?_⟩
  change (∫ d, f d ^ 2 ∂(ENNReal.ofReal L •
    (Measure.count.prod (volume.restrict (Set.Iic T))))) = _
  rw [integral_smul_measure,ENNReal.toReal_ofReal hL.le,smul_eq_mul,integral_prod_symm _ h,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Iic
  intro t ht
  simp only [integral_count,he t ht]

omit [Fintype I] [MeasurableSingletonClass I] [MeasurableSpace I] in
theorem size_eq_lp {f : Ω → ℝ} (hq : 0 < q) (hf : AEStronglyMeasurable f μ) :
    pSize μ q f = lpNorm f (ENNReal.ofReal q) μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by finiteness) hf,
    ENNReal.toReal_ofReal hq.le]
  simp only [pSize,norm_eq_abs]

end Kawasaki.JumpSystem

