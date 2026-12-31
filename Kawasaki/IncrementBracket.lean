import Kawasaki.MartingaleIncrement

/-! The compensated product identity gives the exact covariance of
two increments against every bounded, past-measurable multiplier. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
namespace LinearBracket
variable (h : LinearBracket P 𝓕 T M L c)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
include h hs hst ht

theorem weighted {K : ℝ} (hf : Measurable[𝓕 s] F) (hb : ∀ w, ‖F w‖ ≤ K) :
    (∫ w, F w * (inc M s t w * inc L s t w) ∂P) = (∫ w, F w ∂P) * ((t-s)*c) := by
  have hm := (hf.mono (𝓕.le _) le_rfl).aestronglyMeasurable (μ := P)
  have hi : Integrable F P := Integrable.of_bound hm K (ae_of_all _ hb)
  have hy := (h.product.inc_integrable hs hst ht).bdd_mul hm (ae_of_all _ hb)
  have hz := h.product.weighted hs hst ht hf hy
  have hu : s ∈ Icc 0 T := ⟨hs,hst.trans ht⟩
  have hleft : Integrable (fun w => F w * M s w * inc L s t w) P := by
    simp only [mul_assoc]
    exact ((h.left.lp hu).integrable_mul (h.right.inc_lp hs hst ht)).bdd_mul hm (ae_of_all _ hb)
  have hright : Integrable (fun w => F w * L s w * inc M s t w) P := by
    simp only [mul_assoc]
    exact ((h.right.lp hu).integrable_mul (h.left.inc_lp hs hst ht)).bdd_mul hm (ae_of_all _ hb)
  have hl := h.right.mart.weighted hs hst ht (hf.mul (h.left.mart.adapted hu le_rfl)) hleft
  have hr := h.left.mart.weighted hs hst ht (hf.mul (h.right.mart.adapted hu le_rfl)) hright
  have he (w : W) : F w * (inc M s t w * inc L s t w) =
      F w * inc (corrected M L c) s t w - F w * M s w * inc L s t w -
        F w * L s w * inc M s t w + F w * ((t-s)*c) := by
    unfold inc corrected; ring
  simp_rw [he]
  have h1 : Integrable (fun w => F w * inc (corrected M L c) s t w -
      F w * M s w * inc L s t w) P := hy.sub hleft
  have h2 : Integrable (fun w => F w * inc (corrected M L c) s t w -
      F w * M s w * inc L s t w - F w * L s w * inc M s t w) P := h1.sub hright
  rw [integral_add h2 (hi.mul_const _),
    integral_sub h1 hright,integral_sub hy hleft,hl,hr,hz,integral_mul_const]
  ring

theorem covariance : (∫ w, inc M s t w * inc L s t w ∂P) = (t-s)*c := by
  simpa only [one_mul,integral_const,probReal_univ,one_smul] using
    h.weighted hs hst ht (F := fun _ => 1) measurable_const (fun _ => le_rfl)

end LinearBracket

namespace LinearBracket
variable (h : LinearBracket P 𝓕 T M M c)
include h

theorem variance (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∫ w, (inc M s t w)^2 ∂P) = (t-s)*c := by
  simp only [sq,h.covariance hs hst ht]

theorem second (ht : t ∈ Icc 0 T) : (∫ w, (M t w)^2 ∂P) = t*c := by
  simpa only [inc,h.left.zero,Pi.zero_apply,sub_zero] using h.variance le_rfl ht.1 ht.2

theorem nonneg (ht : 0 < T) : 0 ≤ c := by
  have he := h.second (show T ∈ Icc 0 T from ⟨ht.le,le_rfl⟩)
  exact nonneg_of_mul_nonneg_right ((integral_nonneg fun _ => sq_nonneg _).trans_eq he) ht

end LinearBracket
end Kawasaki
