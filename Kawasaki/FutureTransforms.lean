import Kawasaki.NormalArray

/-! Factorization of the transform of any later sum against a past
event. The coefficients can be repeated and the bracket can be singular. -/
open MeasureTheory Filter Set
open scoped Topology NNReal
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
variable {ι : Type} {N : ι → ℝ → W → ℝ} {v : ι → ι → ℝ}
variable {A : Set W}

def WaveFactor (P : Measure W) (A : Set W) (F : W → ℝ) :=
  (∫ w in A, charWave (F w) ∂P) = P.real A • ∫ w, charWave (F w) ∂P

namespace WaveFactor

theorem zero (P : Measure W) [IsProbabilityMeasure P] (A : Set W) :
    WaveFactor P A (fun _ => 0) := by simp [WaveFactor]

omit [IsProbabilityMeasure P] in
theorem congr {G : W → ℝ} (h : WaveFactor P A F) (he : F =ᵐ[P] G) :
    WaveFactor P A G := by
  have hc : (fun w => charWave (F w)) =ᵐ[P] fun w => charWave (G w) :=
    he.mono fun _ e => congrArg charWave e
  rw [WaveFactor,← integral_congr_ae hc,← integral_congr_ae (ae_restrict_of_ae hc)]
  exact h

theorem append (hf : WaveFactor P A F) (hA : MeasurableSet[𝓕 s] A)
    (hm : Measurable[𝓕 s] F) (h : LinearBracket P 𝓕 T M M c)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    WaveFactor P A (fun w => F w + inc M s t w) := by
  have hi := charWave_cont.measurable.comp hm
  have hw := h.characteristic hs hst ht hi (fun _ => (norm_charWave _).le) 1
  have hv := h.characteristic hs hst ht (hi.indicator hA)
    (fun w => by by_cases he : w ∈ A <;> simp [he]) 1
  simp only [one_mul,← Set.indicator_mul_left A (charWave ∘ F)
    (fun w => charWave (inc M s t w)),integral_indicator (𝓕.le s A hA),
    Function.comp_apply] at hv
  simp only [Function.comp_apply,one_mul] at hw
  unfold WaveFactor at hf ⊢
  simp_rw [charWave_add]
  rw [hv,hw,hf,mul_smul_comm]

end WaveFactor
end Kawasaki
