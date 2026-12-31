import Kawasaki.NormalArray
import Kawasaki.NoiseExtension

/-! The two-time Gram matrix and the resulting Gaussian extension.
A single noise realizes all prescribed martingale coordinates. -/
open MeasureTheory Filter Set
open scoped Topology NNReal
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
variable {ι : Type} {N : ι → ℝ → W → ℝ} {v : ι → ι → ℝ}

theorem LinearBracket.mixed (h : LinearBracket P 𝓕 T M L c)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (∫ w, M s w * L t w ∂P) = s*c := by
  have hs' : s ∈ Icc 0 T := ⟨hs,hst.trans ht⟩
  have hi := h.left.lp hs'
  have he := h.right.orthogonal hs hst ht (h.left.mart.adapted hs' le_rfl) hi
  have h₁ : Integrable (fun w => M s w * L t w) P :=
    hi.integrable_mul (h.right.lp ⟨hs.trans hst,ht⟩)
  have h₂ : Integrable (fun w => M s w * L s w) P := hi.integrable_mul (h.right.lp hs')
  simp only [inc,mul_sub,integral_sub h₁ h₂] at he
  rw [sub_eq_zero.mp he]
  simpa only [inc,h.left.zero,h.right.zero,Pi.zero_apply,sub_zero] using
    h.covariance le_rfl hs (hst.trans ht)

namespace DeterministicBrackets
variable (h : DeterministicBrackets P 𝓕 N v)
include h

theorem mixed (i j : ι) (s t : ℝ≥0) :
    (∫ w, N i s.val w * N j t.val w ∂P) = min s.val t.val * v i j := by
  rcases le_total s.val t.val with he|he
  · rw [min_eq_left he]; exact (h _ t.property i j).mixed s.property he le_rfl
  · rw [min_eq_right he]
    simp_rw [mul_comm (N i s.val _)]
    exact (h _ s.property i j).symm.mixed t.property he le_rfl

def variableAt (h : DeterministicBrackets P 𝓕 N v) (r : ι → ℝ≥0) (i : ι) : Lp ℝ 2 P :=
  (h.lp i (r i)).toLp _

omit [IsProbabilityMeasure P] in
theorem variableAt_eq (r : ι → ℝ≥0) (i : ι) :
    ∀ᵐ w ∂P, h.variableAt r i w = N i (r i).val w := (h.lp i (r i)).coeFn_toLp

theorem extension {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (x : ι → E) (r : ι → ℝ≥0)
    (hx : ∀ i j, inner ℝ (x i) (x j) = min (r i).val (r j).val * v i j) :
    ∃ (s : Set E) (ξ : Isonormal (P.prod (NormalCoordinates.law s)) E),
      ∀ i, ∀ᵐ z ∂P.prod (NormalCoordinates.law s), ξ.action (x i) z = N i (r i).val z.1 := by
  have he (i j : ι) : inner ℝ (x i) (x j) = inner ℝ (h.variableAt r i) (h.variableAt r j) := by
    rw [hx,← h.mixed,random_inner]
    apply integral_congr_ae
    filter_upwards [h.variableAt_eq r i,h.variableAt_eq r j] with w h1 h2
    rw [h1,h2]
  have hg (S : Finset ι) (c : ι → ℝ) : NormalWave (∑ i ∈ S, c i • h.variableAt r i) :=
    (h.normal S c r).lift (lp_sum_rep _ _ (h.variableAt_eq r) S c)
  obtain ⟨s,ξ,hξ⟩ := Isonormal.extension he hg
  refine ⟨s,ξ,fun i => ?_⟩
  rw [hξ i]
  filter_upwards [Isonormal.leftLift_eq (Q := NormalCoordinates.law s) (h.variableAt r i),
    (measurePreserving_fst (ν := NormalCoordinates.law s)).quasiMeasurePreserving.ae
      (h.variableAt_eq r i)] with z hz hz'
  exact hz.trans hz'

end DeterministicBrackets
end Kawasaki
