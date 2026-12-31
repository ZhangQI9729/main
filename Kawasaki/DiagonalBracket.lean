import Kawasaki.BracketAlgebra

/-! Diagonal predictable covariance, with no nondegeneracy hypothesis
on the individual entries. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W}
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
variable {ι J : Type} {B : ι → ℝ → W → ℝ} {v : ι → ℝ}

structure DiagonalBracket (P : Measure W) (𝓕 : Filtration ℝ m) (T : ℝ)
    (B : ι → ℝ → W → ℝ) (v : ι → ℝ) : Prop where
  diag : ∀ i, LinearBracket P 𝓕 T (B i) (B i) (v i)
  off : ∀ i j, i ≠ j → LinearBracket P 𝓕 T (B i) (B j) 0

namespace DiagonalBracket
variable (h : DiagonalBracket P 𝓕 T B v)
include h

theorem reindex {f : J → ι} (hf : Function.Injective f) :
    DiagonalBracket P 𝓕 T (B ∘ f) (v ∘ f) :=
  ⟨fun _ => h.diag _,fun _ _ e => h.off _ _ (hf.ne e)⟩

theorem scale (u : ι → ℝ) :
    DiagonalBracket P 𝓕 T (fun i => u i • B i) (fun i => u i ^ 2 * v i) := by
  refine ⟨fun i => ?_,fun i j e => ?_⟩
  · rw [sq,mul_assoc]; exact (h.diag i).rescale _ _
  · simpa only [mul_zero] using (h.off i j e).rescale (u i) (u j)

variable [Fintype ι]

theorem total_one (j : ι) :
    LinearBracket P 𝓕 T (∑ i, B i) (B j) (v j) := by
  classical
  have ha (i : ι) : LinearBracket P 𝓕 T (B i) (B j) (if i = j then v j else 0) := by
    split
    · subst i; exact h.diag _
    · exact h.off _ _ ‹i ≠ j›
  simpa using LinearBracket.sum_left ha (h.diag j).left Finset.univ

theorem total : LinearBracket P 𝓕 T (∑ i, B i) (∑ i, B i) (∑ i, v i) := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    simpa using LinearBracket.zero_left (SquareMartingale.null P 𝓕 T)
  | inr he =>
    exact LinearBracket.sum_left (fun i => (h.total_one i).symm)
      (h.total_one he.some).left Finset.univ

theorem projection (u : ι → ℝ) :
    LinearBracket P 𝓕 T (∑ i, u i • B i) (∑ i, u i • B i) (∑ i, u i ^ 2 * v i) :=
  (h.scale u).total

end DiagonalBracket

def jointInc (B : ι → ℝ → W → ℝ) (a b : ℝ) (w : W) (i : ι) := inc (B i) a b w

omit m in
theorem inc_projection [Fintype ι] (u : ι → ℝ) (w : W) :
    inc (∑ i, u i • B i) a b w = ∑ i, u i * jointInc B a b w i := by
  simp only [jointInc,inc,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]

end Kawasaki
