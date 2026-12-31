import Kawasaki.NormalIncrement

/-! Gaussianity of arbitrary finite linear combinations of martingale
values at different times, by induction on the last observation time.
Coincident times and correlated coordinates are allowed. -/
open MeasureTheory Filter Set
open scoped Topology NNReal
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
variable {ι : Type} {N : ι → ℝ → W → ℝ} {v : ι → ι → ℝ}

def DeterministicBrackets (P : Measure W) (𝓕 : Filtration ℝ m)
    (N : ι → ℝ → W → ℝ) (v : ι → ι → ℝ) :=
  ∀ T, 0 ≤ T → ∀ i j, LinearBracket P 𝓕 T (N i) (N j) (v i j)

namespace DeterministicBrackets
variable (h : DeterministicBrackets P 𝓕 N v)
include h

omit [IsProbabilityMeasure P] in
theorem adapted (i : ι) {a : ℝ≥0} {t : ℝ≥0} (ht : t ≤ a) :
    Measurable[𝓕 a] (N i t.val) := (h a a.property i i).left.mart.adapted ⟨t.property,ht⟩ ht

omit [IsProbabilityMeasure P] in
theorem lp (i : ι) (t : ℝ≥0) : MemLp (N i t.val) 2 P :=
  (h t t.property i i).left.lp ⟨t.property,le_rfl⟩

theorem normal_aux (S : Finset ι) (u : ι → ℝ) (D : Finset ℝ≥0)
    (r : ι → ℝ≥0) (hr : ∀ i ∈ S, r i ∈ insert 0 D) :
    NormalValue P (fun w => ∑ i ∈ S, u i * N i (r i).val w) := by
  induction D using Finset.induction_on_max generalizing r with
  | h0 =>
    have he (w : W) : (∑ i ∈ S, u i * N i (r i).val w) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hz : r i = 0 := by simpa using hr i hi
      rw [hz]
      change u i * N i 0 w = 0
      rw [(h 0 le_rfl i i).left.zero,Pi.zero_apply,mul_zero]
    simp_rw [he]
    exact NormalValue.zero _
  | step b D hb ih =>
    let a := D.sup id
    have ha : a ∈ insert 0 D := by
      rcases D.eq_empty_or_nonempty with he|he
      · simp [a,he]
      exact Finset.mem_insert_of_mem (by simpa using D.sup_mem_of_nonempty (f := id) he)
    have hab : a ≤ b := Finset.sup_le fun j hj => (hb j hj).le
    let r' (i : ι) := if r i = b then a else r i
    have hr' (i : ι) (hi : i ∈ S) : r' i ∈ insert 0 D := by
      unfold r'
      split
      · exact ha
      · rename_i hn; simpa [Finset.mem_insert,hn] using hr i hi
    have hl (i) (hi : i ∈ S) : r' i ≤ a := by
      rcases Finset.mem_insert.mp (hr' i hi) with he|he
      · rw [he]; exact bot_le
      exact Finset.le_sup (f := id) he
    let F (w : W) := ∑ i ∈ S, u i * N i (r' i).val w
    have hm : Measurable[𝓕 a] F := by
      have he (i) (hi : i ∈ S) := h.adapted i (hl i hi)
      letI : MeasurableSpace W := 𝓕 a
      exact Finset.measurable_sum S (fun i hi => measurable_const.mul (he i hi))
    have hi : MemLp F 2 P := memLp_finset_sum S fun i _ => (h.lp i (r' i)).const_mul _
    let c (i : ι) := if r i = b then u i else 0
    obtain ⟨z,hz⟩ := LinearBracket.combination (h b b.property) S c
    have hg := (ih r' hr').append hm hi hz a.property hab le_rfl
    have he (w) : F w + inc (∑ i ∈ S, c i • N i) a b w = ∑ i ∈ S, u i * N i (r i).val w := by
      simp only [F,inc,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases e : r i = b <;> simp [c,r',e]
    exact (show (fun w => F w + inc (∑ i ∈ S, c i • N i) a b w) =
      (fun w => ∑ i ∈ S, u i * N i (r i).val w) from funext he) ▸
      (show NormalValue P (fun w => F w + inc (∑ i ∈ S, c i • N i) a b w) from hg)

theorem normal (S : Finset ι) (u : ι → ℝ) (r : ι → ℝ≥0) :
    NormalValue P (fun w => ∑ i ∈ S, u i * N i (r i).val w) :=
  h.normal_aux S u (S.image r) r fun _ hi => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)

end DeterministicBrackets
end Kawasaki
