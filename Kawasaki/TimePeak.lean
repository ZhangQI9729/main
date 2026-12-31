import Kawasaki.PeakL1

/-! A real-time primitive with integrable random integrand. Right continuity
and boundedness are only needed outside a single null event. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℝ} {F : Ω × ℝ → ℝ}

def primitive (F : Ω × ℝ → ℝ) (t : ℝ) (w : Ω) := ∫ r in (0:ℝ)..t, F (w,r)

omit [MeasurableSpace Ω] in
theorem primitive_mono {w : Ω} (hi : IntegrableOn (fun r => F (w,r)) (Set.Ioc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |primitive F t w| ≤ ∫ r in Set.Ioc 0 T, |F (w,r)| := by
  rw [primitive,intervalIntegral.integral_of_le ht.1]
  apply abs_integral_le_integral_abs.trans
  exact setIntegral_mono_set hi.abs (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ h => Set.Ioc_subset_Ioc le_rfl ht.2 h)

theorem time_peak (hT : 0 ≤ T) (hm : Measurable F)
    (hi : Integrable F (P.prod (volume.restrict (Set.Ioc 0 T)))) :
    Integrable (peak (primitive F) 0 T) P ∧
    0 ≤ (∫ w, peak (primitive F) 0 T w ∂P) ∧
    (∫ w, peak (primitive F) 0 T w ∂P) ≤ ∫ r in Set.Ioc 0 T, ∫ w, |F (w,r)| ∂P := by
  obtain ⟨A,hA,hmA,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp hi.prod_right_ae)
  have hs : ∀ᵐ w ∂P, w ∉ A := by simpa only [ae_iff,not_not] using h0
  have hg {w : Ω} (hw : w ∉ A) : IntegrableOn (fun r => F (w,r)) (Set.Ioc 0 T) :=
    by_contra fun he => hw (hA he)
  let U (t : ℝ) := Aᶜ.indicator (primitive F t)
  have had : RegularOn U 0 T := by
    constructor
    · intro w t ht
      by_cases hw : w ∈ A
      · simp only [U,Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hw)]
        exact continuousWithinAt_const
      simp only [U,Set.indicator_of_mem (Set.mem_compl hw),primitive]
      apply ContinuousWithinAt.mono_of_mem_nhdsWithin (t := Set.Icc 0 T)
      · refine intervalIntegral.continuousWithinAt_primitive (measure_singleton _) ?_
        rw [min_self,max_eq_right hT,intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
        exact hg hw
      · filter_upwards [Ico_mem_nhdsGE ht.2] with r hr
        exact ⟨ht.1.trans hr.1,hr.2.le⟩
    · intro w
      by_cases hw : w ∈ A
      · exact ⟨0, fun t _ => by simp [U,hw]⟩
      exact ⟨_,fun _ ht => by rw [show U _ w = primitive F _ w from
        Set.indicator_of_mem (Set.mem_compl hw) _]; exact primitive_mono (hg hw) ht⟩
  have hme : Measurable (peak U 0 T) := by
    apply had.measurable hT
    intro t ht
    apply Measurable.indicator _ hmA.compl
    unfold primitive
    simp only [intervalIntegral.integral_of_le ht.1]
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have he : peak (primitive F) 0 T =ᵐ[P] peak U 0 T := by
    filter_upwards [hs] with w hw
    exact peak_congr fun _ _ => (Set.indicator_of_mem (Set.mem_compl hw) _).symm
  have hb : ∀ᵐ w ∂P, peak U 0 T w ≤ ∫ r in Set.Ioc 0 T, |F (w,r)| := by
    filter_upwards [hs,he] with w hw ew
    rw [← ew]
    exact peak_le hT fun _ ht => primitive_mono (hg hw) ht
  have hi' := hi.abs.integral_prod_left
  have hu := hi'.mono' hme.aestronglyMeasurable (by
    filter_upwards [hb] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (had.nonneg hT w)]; exact hw)
  rw [integral_congr_ae he]
  exact ⟨hu.congr he.symm,integral_nonneg (had.nonneg hT),
    (integral_mono_ae hu hi' hb).trans_eq (integral_integral_swap hi.abs)⟩

end Kawasaki
