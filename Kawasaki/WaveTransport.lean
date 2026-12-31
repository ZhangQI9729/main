import Kawasaki.SignedFourier

/-! Integrate the derivative on the unit interval and use uniqueness
of Fourier transforms, retaining the full signed identity. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Chaos
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u r θ : ι → ℝ} {X : Ω → ι → ℝ} {g : ι → Ω → ℝ} {i : ι} {t : ℝ}

local instance : IsProbabilityMeasure unitTime :=
  ⟨by simp [unitTime,volume_Ioc]⟩

variable {Z : ℝ → Ω → ι → ℝ} {G : Ω → ℝ}
    (hz : Measurable (fun z : Ω × ℝ => Z z.2 z.1))
    (hi : Integrable G P)
    (hd : ∀ θ t, HasDerivAt (fun s => cf P (Z s) θ) (moment P (Z t) θ G) t)
include hz hi hd

omit [IsProbabilityMeasure P] in
theorem transport_transform [SFinite P] (θ : ι → ℝ) :
    cf P (Z 1) θ - cf P (Z 0) θ =
      moment (P.prod unitTime) (fun z => Z z.2 z.1) θ (G ∘ Prod.fst) := by
  have hf := moment_int hz θ (hi.comp_fst unitTime)
  have hg : Integrable (fun t => moment P (Z t) θ G) unitTime := hf.integral_prod_right
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => cf P (Z s) θ) (f' := fun t => moment P (Z t) θ G)
    (fun t _ => hd θ t) ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hg)
  rw [← he,intervalIntegral.integral_of_le zero_le_one]
  exact (integral_prod_symm _ hf).symm

theorem transport_set (hm : Measurable G) {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    |(P.map (Z 1)).real s - (P.map (Z 0)).real s| ≤ ∫ z, |G z| ∂P := by
  have ht (t) : Measurable (Z t) :=
    hz.comp (measurable_prodMk_right (y := t))
  have he := signed_set (ht 0) (ht 1) hz (hm.comp measurable_fst)
    (hi.comp_fst unitTime) (transport_transform hz hi hd) hs
  simp only [Function.comp_apply] at he
  rw [integral_prod _ (hi.comp_fst unitTime).abs] at he
  simpa only [integral_const,probReal_univ,one_smul] using he

omit hz hi hd in
theorem Stein.finite_tv (h : Stein P X u g) (r : ι → ℝ)
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    |((P.prod (normalProduct u)).map (rotate X r 1)).real s - (P.map X).real s| ≤
      √(rotationCost P u r g) := by
  obtain ⟨hj,he⟩ := h.weight r
  have hx : rotate X r 0 = X ∘ Prod.fst := by ext; simp [rotate]
  have hg := transport_set (Z := rotate X r) (rotate_joint h.meas r) hj
    (h.deriv r) (rotation_meas h.drift r) hs
  rw [hx,← Measure.map_map h.meas measurable_fst,Measure.map_fst_prod,
    measure_univ,one_smul] at hg
  exact hg.trans he

end Kawasaki.Reversal
