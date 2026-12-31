import Kawasaki.MartingaleIncrement

/-! Transfer of the martingale identities to indistinguishable adapted
versions, including versions chosen simultaneously for all windows. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
variable {M' L' : ℝ → W → ℝ}

theorem OnWindow.transfer (h : OnWindow P 𝓕 T M) (hT : 0 ≤ T)
    (hz : M' 0 = 0) (hm : ∀ t ∈ Icc 0 T, Measurable[𝓕 t] (M' t))
    (he : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, M t w = M' t w) : OnWindow P 𝓕 T M' := by
  have he' (t : ℝ) (ht : t ∈ Icc 0 T) : M t =ᵐ[P] M' t := he.mono fun _ e => e t ht
  refine martingale_window hT hz hm (fun t ht => (h.integrable ht).congr (he' _ ht)) ?_
  intro s t hs hst ht A hA
  rw [← integral_congr_ae (ae_restrict_of_ae (he' s ⟨hs,hst.trans ht⟩)),
      ← integral_congr_ae (ae_restrict_of_ae (he' t ⟨hs.trans hst,ht⟩)),h.eq hs hst ht hA]

theorem SquareMartingale.transfer (h : SquareMartingale P 𝓕 T M) (hT : 0 ≤ T)
    (hz : M' 0 = 0) (hm : ∀ t ∈ Icc 0 T, Measurable[𝓕 t] (M' t))
    (he : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, M t w = M' t w) : SquareMartingale P 𝓕 T M' where
  zero := hz
  cont := by
    filter_upwards [he,h.cont] with w hw hc
    exact hc.congr fun t ht => (hw t ht).symm
  mart := h.mart.transfer hT hz hm he
  square t ht := (h.square t ht).congr (he.mono fun w hw =>
    congrArg (fun x : ℝ => x^2) (hw t ht))

theorem LinearBracket.transfer (h : LinearBracket P 𝓕 T M L c) (hT : 0 ≤ T)
    (hz : M' 0 = 0) (hm : ∀ t ∈ Icc 0 T, Measurable[𝓕 t] (M' t))
    (he : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, M t w = M' t w)
    (hz' : L' 0 = 0) (hm' : ∀ t ∈ Icc 0 T, Measurable[𝓕 t] (L' t))
    (he' : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, L t w = L' t w) :
    LinearBracket P 𝓕 T M' L' c := by
  refine ⟨h.left.transfer hT hz hm he,h.right.transfer hT hz' hm' he',
    h.product.transfer hT ?_ ?_ ?_⟩
  · ext; simp [corrected,hz]
  · intro t ht
    exact ((hm t ht).mul (hm' t ht)).sub measurable_const
  · filter_upwards [he,he'] with w hw hw' t ht
    rw [corrected,corrected,hw t ht,hw' t ht]

end Kawasaki
