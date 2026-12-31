import Kawasaki.MeshRemainder

/-! Complex past tests of the first two conditional moments. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
variable {G : W → ℂ} {K : ℝ}

theorem complex_weighted (hg : Measurable[𝓕 s] G) (hb : ∀ w, ‖G w‖ ≤ K)
    (hi : Integrable F P) (d : ℝ)
    (he : ∀ g : W → ℝ, Measurable[𝓕 s] g → (∀ w, ‖g w‖ ≤ K) →
      (∫ w, g w * F w ∂P) = (∫ w, g w ∂P) * d) :
    (∫ w, G w * (F w:ℂ) ∂P) = (∫ w, G w ∂P) * (d:ℂ) := by
  have hm := (hg.mono (𝓕.le s) le_rfl).aestronglyMeasurable (μ := P)
  have hG := Integrable.of_bound hm K (ae_of_all P hb)
  have hF : Integrable (fun w => G w * (F w:ℂ)) P :=
    hi.ofReal.bdd_mul hm (ae_of_all P hb)
  have hre := he _ (Complex.measurable_re.comp hg)
    (fun w => (Complex.abs_re_le_norm _).trans (hb w))
  have him := he _ (Complex.measurable_im.comp hg)
    (fun w => (Complex.abs_im_le_norm _).trans (hb w))
  have re' (f : W → ℂ) (hf : Integrable f P) :
      (∫ w, f w ∂P).re = ∫ w, (f w).re ∂P := (integral_re hf).symm
  have im' (f : W → ℂ) (hf : Integrable f P) :
      (∫ w, f w ∂P).im = ∫ w, (f w).im ∂P := (integral_im hf).symm
  apply Complex.ext
  · rw [re' _ hF]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,re' _ hG]
    exact hre
  · rw [im' _ hF]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,im' _ hG]
    exact him

theorem OnWindow.complex_zero (h : OnWindow P 𝓕 T M) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hg : Measurable[𝓕 s] G) (hb : ∀ w, ‖G w‖ ≤ K) :
    (∫ w, G w * (inc M s t w : ℂ) ∂P) = 0 := by
  have hi := h.inc_integrable hs hst ht
  have he : ∀ g : W → ℝ, Measurable[𝓕 s] g → (∀ w, ‖g w‖ ≤ K) →
      (∫ w, g w * inc M s t w ∂P) = (∫ w, g w ∂P) * 0 := by
    intro g hm hb
    rw [mul_zero]
    exact h.weighted hs hst ht hm
      (hi.bdd_mul (hm.mono (𝓕.le s) le_rfl).aestronglyMeasurable (ae_of_all _ hb))
  simpa using complex_weighted hg hb hi 0 he

theorem LinearBracket.complex_square (h : LinearBracket P 𝓕 T M M c) (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ T) (hg : Measurable[𝓕 s] G) (hb : ∀ w, ‖G w‖ ≤ K) :
    (∫ w, G w * ((inc M s t w ^ 2:ℝ):ℂ) ∂P) = (∫ w, G w ∂P) * (((t-s)*c:ℝ):ℂ) := by
  apply complex_weighted hg hb (h.left.inc_lp hs hst ht).integrable_sq
  intro g hm hb
  simp only [sq]
  exact h.weighted hs hst ht hm hb

end Kawasaki
