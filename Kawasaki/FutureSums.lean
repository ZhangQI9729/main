import Kawasaki.FutureTransforms

/-! Simultaneous independence of all future martingale increments
at the level of the joint characteristic function. -/
open MeasureTheory Filter Set
open scoped Topology NNReal
noncomputable section
namespace Kawasaki
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {T c s t a b : ℝ} {F : W → ℝ}
variable {ι : Type} {N : ι → ℝ → W → ℝ} {v : ι → ι → ℝ}
namespace DeterministicBrackets
variable {A : Set W} {u : ℝ≥0}
    (h : DeterministicBrackets P 𝓕 N v) (hA : MeasurableSet[𝓕 u.val] A)
include h hA

theorem future_aux (S : Finset ι) (c : ι → ℝ) (D : Finset ℝ≥0) (r : ι → ℝ≥0)
    (hr : ∀ i ∈ S, u ≤ r i ∧ r i ∈ insert u D) :
    WaveFactor P A (fun w => ∑ i ∈ S, c i * inc (N i) u.val (r i).val w) := by
  induction D using Finset.induction_on_max generalizing r with
  | h0 =>
    have he (w : W) : (∑ i ∈ S, c i * inc (N i) u.val (r i).val w) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hz : r i = u := by simpa using (hr i hi).2
      rw [hz,inc,sub_self,mul_zero]
    simp_rw [he]
    exact WaveFactor.zero _ _
  | step b D hb ih =>
    by_cases hu : u ≤ b
    case neg =>
      apply ih
      intro i hi
      have hn : r i ≠ b := fun e => hu ((hr i hi).1.trans_eq e)
      exact ⟨(hr i hi).1,by simpa [Finset.mem_insert,hn] using (hr i hi).2⟩
    let a := (insert u D).sup id
    have ha : a ∈ insert u D := by
      simpa only [Set.image_id] using (insert u D).sup_mem_of_nonempty (f := id) (Finset.insert_nonempty _ _)
    have hua : u ≤ a := Finset.le_sup (f := id) (Finset.mem_insert_self _ _)
    have hab : a ≤ b := by
      apply Finset.sup_le
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|e
      · exact hu
      exact (hb i e).le
    let r' (i : ι) := if r i = b then a else r i
    have hr' (i : ι) (hi : i ∈ S) : u ≤ r' i ∧ r' i ∈ insert u D := by
      unfold r'
      split
      · exact ⟨hua,ha⟩
      · rename_i hn
        exact ⟨(hr i hi).1,by simpa [Finset.mem_insert,hn] using (hr i hi).2⟩
    let G (w : W) := ∑ i ∈ S, c i * inc (N i) u.val (r' i).val w
    have hm : Measurable[𝓕 a.val] G := by
      have he (i) (hi : i ∈ S) : Measurable[𝓕 a.val] (inc (N i) u.val (r' i).val) :=
        (h.adapted i (t := r' i) (a := a) (Finset.le_sup (f := id) (hr' i hi).2)).sub
          (h.adapted i hua)
      letI : MeasurableSpace W := 𝓕 a.val
      exact Finset.measurable_sum S (fun i hi => measurable_const.mul (he i hi))
    let d (i : ι) := if r i = b then c i else 0
    obtain ⟨z,hz⟩ := LinearBracket.combination (h b b.property) S d
    have hg : WaveFactor P A (fun w => G w + inc (∑ i ∈ S, d i • N i) a b w) :=
      (ih r' hr').append (𝓕.mono (show u.val ≤ a.val from hua) _ hA) hm hz a.property hab le_rfl
    apply hg.congr
    refine ae_of_all _ fun w => ?_
    simp only [G,inc,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : r i = b <;> simp [d,r',e]
    ring

theorem future (S : Finset ι) (c : ι → ℝ) (r : ι → ℝ≥0) (hr : ∀ i, u ≤ r i) :
    WaveFactor P A (fun w => ∑ i ∈ S, c i * inc (N i) u.val (r i).val w) :=
  h.future_aux hA S c (S.image r) r fun i hi =>
    ⟨hr i,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)⟩

end DeterministicBrackets
end Kawasaki
