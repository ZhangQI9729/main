import Kawasaki.LinearBracket

/-! Conditional centering and square-integrability of the increments
of a continuous square-integrable martingale on a finite window. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}

def inc (M : ℝ → W → ℝ) (s t : ℝ) (w : W) := M t w - M s w

namespace OnWindow
variable (h : OnWindow P 𝓕 T M)
include h

omit [IsProbabilityMeasure P] in
theorem adapted {u : ℝ} (hs : s ∈ Icc 0 T) (hu : s ≤ u) : Measurable[𝓕 u] (M s) := by
  have hm := (Martingale.stronglyAdapted h s).measurable
  rw [clipTime_eq hs] at hm
  exact hm.mono (𝓕.mono hu) le_rfl

omit [IsProbabilityMeasure P] in
theorem integrable (hs : s ∈ Icc 0 T) : Integrable (M s) P := by
  have hi := Martingale.integrable h s
  rwa [clipTime_eq hs] at hi

variable (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
include hs hst ht

omit [IsProbabilityMeasure P] in
theorem inc_integrable : Integrable (inc M s t) P :=
  (h.integrable ⟨hs.trans hst,ht⟩).sub (h.integrable ⟨hs,hst.trans ht⟩)

theorem centered : P[inc M s t | 𝓕 s] =ᵐ[P] 0 := by
  have he := Martingale.condExp_ae_eq h hst
  rw [clipTime_eq (show s ∈ Icc 0 T from ⟨hs,hst.trans ht⟩),
      clipTime_eq (show t ∈ Icc 0 T from ⟨hs.trans hst,ht⟩)] at he
  have hs' := h.integrable ⟨hs,hst.trans ht⟩
  have hi := condExp_sub (m := 𝓕 s) (h.integrable ⟨hs.trans hst,ht⟩) hs'
  rw [condExp_of_stronglyMeasurable (𝓕.le s) (h.adapted ⟨hs,hst.trans ht⟩
    le_rfl).stronglyMeasurable hs'] at hi
  exact hi.trans (by filter_upwards [he] with w hw; rw [Pi.sub_apply,hw,sub_self,Pi.zero_apply])

theorem weighted (hf : Measurable[𝓕 s] F) (hi : Integrable (fun w => F w * inc M s t w) P) :
    (∫ w, F w * inc M s t w ∂P) = 0 := by
  have he := condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hi
    (h.inc_integrable hs hst ht)
  have hz : P[F * inc M s t | 𝓕 s] =ᵐ[P] 0 := by
    filter_upwards [he,h.centered hs hst ht] with w hw hw'
    rw [hw,Pi.mul_apply,hw',Pi.zero_apply,mul_zero]
  change (∫ w, (F * inc M s t) w ∂P) = 0
  rw [← integral_condExp (𝓕.le s),integral_congr_ae hz]
  simp

end OnWindow

namespace SquareMartingale
variable (h : SquareMartingale P 𝓕 T M)
include h

omit [IsProbabilityMeasure P] in
theorem lp (hs : s ∈ Icc 0 T) : MemLp (M s) 2 P :=
  (memLp_two_iff_integrable_sq ((h.mart.adapted hs le_rfl).mono (𝓕.le s) le_rfl
    |>.aestronglyMeasurable)).mpr (h.square s hs)

omit [IsProbabilityMeasure P] in
theorem inc_lp (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    MemLp (inc M s t) 2 P :=
  (h.lp ⟨hs.trans hst,ht⟩).sub (h.lp ⟨hs,hst.trans ht⟩)

theorem orthogonal (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hf : Measurable[𝓕 s] F) (hi : MemLp F 2 P) : (∫ w, F w * inc M s t w ∂P) = 0 :=
  h.mart.weighted hs hst ht hf (hi.integrable_mul (h.inc_lp hs hst ht))

end SquareMartingale
end Kawasaki
