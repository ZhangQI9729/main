import Kawasaki.PredSpace

/-! Integrate a pointwise finite random measure in expectation.
Agreement on a generating π-system implies agreement against all
integrable predictable tests. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {Ω E : Type} {filt : MeasurableSpace Ω} {m : MeasurableSpace Ω} [mE : MeasurableSpace E]
    {μ : Measure Ω} {K L : Ω → Measure E}

structure CompareOn (filt : MeasurableSpace Ω) (μ : @Measure Ω m) (K L : Ω → Measure E)
    (A : Set E) : Prop where
  left : Measurable[filt] (fun w => (K w).real A)
  right : Measurable[filt] (fun w => (L w).real A)
  hi : Integrable (fun w => (K w).real A) μ
  hj : Integrable (fun w => (L w).real A) μ
  eq : (∫ w, (K w).real A ∂μ) = ∫ w, (L w).real A ∂μ

structure Compensates (filt : MeasurableSpace Ω) (μ : @Measure Ω m) (K L : Ω → Measure E) : Prop where
  le : filt ≤ m
  left : Measurable[filt] K
  right : Measurable[filt] L
  eq : μ.bind K = μ.bind L

theorem measurable_real_values [∀ w, IsFiniteMeasure (K w)] {s : Set (Set E)}
    (hgen : mE = MeasurableSpace.generateFrom s) (hpi : IsPiSystem s)
    (hb : ∀ A ∈ s, Measurable[filt] (fun w => (K w).real A))
    (hu : Measurable[filt] (fun w => (K w).real Set.univ)) : Measurable[filt] K := by
  have he (A : Set E) : (fun w => ENNReal.ofReal ((K w).real A)) = fun w => K w A :=
    funext fun _ => ofReal_measureReal
  apply Measurable.measure_of_isPiSystem (mα := filt) hgen hpi
  · intro A hA
    rw [← he A]
    exact (hb A hA).ennreal_ofReal
  · rw [← he Set.univ]
    exact hu.ennreal_ofReal

theorem bind_real [∀ w, IsFiniteMeasure (K w)] (hK : Measurable K)
    {A : Set E} (ha : MeasurableSet A) (hi : Integrable (fun w => (K w).real A) μ) :
    μ.bind K A = ENNReal.ofReal (∫ w, (K w).real A ∂μ) := by
  rw [Measure.bind_apply ha hK.aemeasurable,ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => measureReal_nonneg)]
  exact lintegral_congr_ae (Eventually.of_forall fun _ => (ofReal_measureReal (by finiteness)).symm)

theorem compare_generate [∀ w, IsFiniteMeasure (K w)] [∀ w, IsFiniteMeasure (L w)]
    (hle : filt ≤ m) {s : Set (Set E)} (hgen : mE = MeasurableSpace.generateFrom s)
    (hpi : IsPiSystem s) (hb : ∀ A ∈ s, CompareOn filt μ K L A)
    (hu : CompareOn filt μ K L Set.univ) : Compensates filt μ K L := by
  have hk := measurable_real_values hgen hpi (fun A hA => (hb A hA).left) hu.left
  have hl := measurable_real_values hgen hpi (fun A hA => (hb A hA).right) hu.right
  have hK := hk.mono hle le_rfl
  have hL := hl.mono hle le_rfl
  have he (A : Set E) (ha : MeasurableSet A) (hc : CompareOn filt μ K L A) : μ.bind K A = μ.bind L A := by
    rw [bind_real hK ha hc.hi,bind_real hL ha hc.hj,hc.eq]
  haveI : IsFiniteMeasure (μ.bind K) :=
    ⟨by rw [bind_real hK MeasurableSet.univ hu.hi]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hle,hk,hl,ext_of_generate_finite _ hgen hpi (fun A hA => he A ?_ (hb A hA))
    (he _ MeasurableSet.univ hu)⟩
  exact (show MeasurableSpace.generateFrom s ≤ mE from hgen.ge) _
    (MeasurableSpace.measurableSet_generateFrom hA)

theorem measurable_random_integral (hk : Measurable[filt] K) {f : E → ℝ} (hf : Measurable f) :
    Measurable[filt] (fun w => ∫ x, f x ∂K w) :=
  (hf.stronglyMeasurable.integral_kernel (κ := @Kernel.mk Ω E filt mE K hk)).measurable

theorem bind_integral (hk : Measurable K) {f : E → ℝ} (hf : Integrable f (μ.bind K)) :
    Integrable (fun w => ∫ x, f x ∂K w) μ ∧
    (∫ w, ∫ x, f x ∂K w ∂μ) = ∫ x, f x ∂μ.bind K := by
  let κ : Kernel Ω E := ⟨K,hk⟩
  change Integrable f (μ.bind κ) at hf
  rw [Measure.comp_eq_comp_const_apply] at hf
  exact ⟨hf.integral_comp,(Kernel.integral_comp hf).symm⟩

theorem Compensates.integral (hc : Compensates filt μ K L) {f : E → ℝ} (hf : Measurable f)
    (hi : ∀ᵐ w ∂μ, Integrable f (L w))
    (hj : Integrable (fun w => ∫ x, ‖f x‖ ∂L w) μ) :
    Integrable (fun w => ∫ x, f x ∂K w) μ ∧ Integrable (fun w => ∫ x, f x ∂L w) μ ∧
    (∫ w, ∫ x, f x ∂K w ∂μ) = ∫ w, ∫ x, f x ∂L w ∂μ := by
  let η : Kernel Ω E := ⟨L,hc.right.mono hc.le le_rfl⟩
  have hL : Integrable f (μ.bind L) :=
    (Measure.integrable_comp_iff (κ := η) hf.aestronglyMeasurable).mpr ⟨hi,hj⟩
  have hK : Integrable f (μ.bind K) := by rwa [hc.eq]
  obtain ⟨hiK,heK⟩ := bind_integral (hc.left.mono hc.le le_rfl) hK
  obtain ⟨hiL,heL⟩ := bind_integral (hc.right.mono hc.le le_rfl) hL
  exact ⟨hiK,hiL,by rw [heK,hc.eq,heL]⟩

end Kawasaki.JumpSystem

