import Kawasaki.GaussianShift

/-! Moving real densities in L¹. The same formula applies to the
signed right hand side of the translation identity. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Quadratic
variable {J Ω : Type} [DecidableEq J] {u : J → ℝ} {i : J} {s t a b v : ℝ}
    {F G : (J → ℝ) → ℝ}

def pull (u : J → ℝ) (i : J) (F : (J → ℝ) → ℝ) (t : ℝ) (x : J → ℝ) :=
  shiftFactor (u i) t (x i) * F (shift i (-t) x)

theorem pull_joint (u : J → ℝ) (i : J) (hF : Measurable F) :
    Measurable (fun z : (J → ℝ) × ℝ => pull u i F z.2 z.1) := by
  unfold pull
  refine Measurable.mul ?_ (hF.comp ((shift_joint i).comp
    (measurable_fst.prodMk measurable_snd.neg)))
  unfold shiftFactor; fun_prop

theorem pull_meas (u : J → ℝ) (i : J) (hF : Measurable F) (t : ℝ) :
    Measurable (pull u i F t) :=
  ((factor_meas _ _).comp (measurable_pi_apply _)).mul (hF.comp (shift_meas _ _))

theorem pull_integral (hu : 0 < u i) (hf : Measurable F) (t : ℝ) :
    (∫ x, pull u i F t x ∂product u) = ∫ x, F x ∂product u := by
  have hm := hf.comp (shift_meas i (-t))
  have he := integral_map (μ := product u) (shift_meas i t).aemeasurable hm.aestronglyMeasurable
  rw [product_shift hu t,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun x : J → ℝ => ENNReal.ofReal (shiftFactor (u i) t (x i))) from
      ((factor_meas _ _).comp (measurable_pi_apply i)).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at he
  simpa only [Function.comp_apply,shifts,neg_add_cancel,shift_zero,
    ENNReal.toReal_ofReal (factor_pos _ _ _).le,smul_eq_mul,pull] using he

theorem pull_int (hu : 0 < u i) (hf : Measurable F) (hi : Integrable F (product u)) (t : ℝ) :
    Integrable (pull u i F t) (product u) := by
  have hm := hf.comp (shift_meas i (-t))
  have he := integrable_map_measure (μ := product u) hm.aestronglyMeasurable
    (shift_meas i t).aemeasurable
  rw [product_shift hu t,integrable_withDensity_iff_integrable_smul'
    (show Measurable (fun x : J → ℝ => ENNReal.ofReal (shiftFactor (u i) t (x i))) from
      ((factor_meas _ _).comp (measurable_pi_apply i)).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at he
  simpa only [Function.comp_def,shifts,neg_add_cancel,shift_zero,
    ENNReal.toReal_ofReal (factor_pos _ _ _).le,smul_eq_mul,pull] using
    he.mpr (by simpa [Function.comp_def,shifts] using hi)

theorem pull_test (hu : 0 < u i) (hf : Measurable F) (hg : Measurable G) (t : ℝ) :
    (∫ x, pull u i F t x * G x ∂product u) = ∫ x, F x * G (shift i t x) ∂product u := by
  simpa only [Function.comp_apply,pull,shifts,add_neg_cancel,shift_zero,mul_assoc] using
    pull_integral hu (hf.mul (hg.comp (shift_meas i t))) t

theorem pull_norm (hu : 0 < u i) (hf : Measurable F) (t : ℝ) :
    (∫ x, ‖pull u i F t x‖ ∂product u) = ∫ x, ‖F x‖ ∂product u := by
  simpa only [pull,norm_mul,Real.norm_of_nonneg (factor_pos _ _ _).le]
    using pull_integral hu hf.norm t

theorem pull_prod (hu : 0 < u i) (hf : Measurable F) (hi : Integrable F (product u))
    (L : ℝ) (τ : Measure ℝ) [IsFiniteMeasure τ] :
    Integrable (fun z : (J → ℝ) × ℝ => pull u i F (z.2*L) z.1) ((product u).prod τ) := by
  have hm : Measurable (fun z : (J → ℝ) × ℝ => pull u i F (z.2*L) z.1) :=
    (pull_joint u i hf).comp (show Measurable (fun z : (J → ℝ) × ℝ => (z.1,z.2*L)) from
      measurable_fst.prodMk (measurable_snd.mul_const L))
  refine (integrable_prod_iff' (f := fun z : (J → ℝ) × ℝ => pull u i F (z.2*L) z.1)
    hm.aestronglyMeasurable).mpr ⟨ae_of_all _ fun t => pull_int hu hf hi (t*L),?_⟩
  simp only [pull_norm hu hf]
  exact integrable_const _

end Kawasaki.Reversal
