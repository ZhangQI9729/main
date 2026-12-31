import Kawasaki.NormalWave
import Kawasaki.BracketAlgebra

/-! The scalar Gaussian identity is stable under appending a
martingale increment with deterministic bracket, measured after
a past-measurable Gaussian sum. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}

def NormalValue (P : Measure W) (F : W → ℝ) :=
  (∫ w, charWave (F w) ∂P) = Complex.exp (-((∫ w, (F w)^2 ∂P : ℝ):ℂ)/2)

theorem NormalValue.zero (P : Measure W) [IsProbabilityMeasure P] :
    NormalValue P (fun _ => 0) := by simp [NormalValue]

omit [IsProbabilityMeasure P] in
theorem NormalValue.lift {X : Lp ℝ 2 P} (hf : NormalValue P F) (he : ∀ᵐ w ∂P, X w = F w) :
    NormalWave X := by
  rw [NormalWave,transformOne,← random_second,
    integral_congr_ae (show (fun w => charWave (X w)) =ᵐ[P] (fun w => charWave (F w))
      from he.mono fun _ h => congrArg charWave h),
    integral_congr_ae (show (fun w => X w^2) =ᵐ[P] (fun w => F w^2)
      from he.mono fun _ h => congrArg (fun x : ℝ => x^2) h)]
  exact hf

theorem NormalValue.append (hf : NormalValue P F) (hm : Measurable[𝓕 s] F)
    (hi : MemLp F 2 P) (h : LinearBracket P 𝓕 T M M c)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    NormalValue P (fun w => F w + inc M s t w) := by
  have hh := h.characteristic hs hst ht (charWave_cont.measurable.comp hm)
    (fun _ => (norm_charWave _).le) 1
  have hu := h.left.inc_lp hs hst ht
  have he : (∫ w, (F w + inc M s t w)^2 ∂P) = (∫ w, F w^2 ∂P) + (t-s)*c := by
    simp_rw [add_sq,mul_assoc]
    have h1 : Integrable (fun w => 2 * (F w * inc M s t w)) P :=
      (hi.integrable_mul hu).const_mul 2
    have h2 : Integrable (fun w => F w^2 + 2 * (F w * inc M s t w)) P := hi.integrable_sq.add h1
    rw [integral_add h2 hu.integrable_sq,integral_add hi.integrable_sq h1,
      integral_const_mul,h.left.orthogonal hs hst ht hm hi,h.variance hs hst ht,mul_zero,add_zero]
  unfold NormalValue at hf ⊢
  simp only [Function.comp_apply,one_mul,Complex.ofReal_one,one_pow,mul_one] at hh
  simp_rw [charWave_add]
  rw [hh,hf,he,Complex.ofReal_add,← Complex.exp_add]
  congr 1; ring

omit [IsProbabilityMeasure P] in
theorem LinearBracket.combination {ι : Type} {N : ι → ℝ → W → ℝ} {v : ι → ι → ℝ}
    (h : ∀ i j, LinearBracket P 𝓕 T (N i) (N j) (v i j)) (S : Finset ι) (u : ι → ℝ) :
    ∃ r, LinearBracket P 𝓕 T (∑ i ∈ S, u i • N i) (∑ i ∈ S, u i • N i) r := by
  have he (j : ι) := LinearBracket.sum_left (fun i => (h i j).rescale (u i) (u j))
    ((h j j).left.smul (u j)) S
  rcases S.eq_empty_or_nonempty with hr|⟨i,_⟩
  · subst S
    rw [Finset.sum_empty]
    exact ⟨0,LinearBracket.zero_left (SquareMartingale.null _ _ _)⟩
  exact ⟨_,LinearBracket.sum_left (fun j => (he j).symm) (he i).left S⟩

end Kawasaki
