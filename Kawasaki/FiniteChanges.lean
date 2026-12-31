import Kawasaki.PathRanks

/-! The expected number of changes along every finite partition of
[a,b] is at most the total rate bound times b-a. Pass to all finite
subsets of a countable time set by a directed union. -/
open MeasureTheory Filter Finset
open scoped ENNReal
noncomputable section
namespace Kawasaki.JumpSystem.RawChain
variable {S B Ω : Type} [Fintype S] [Fintype B] [DecidableEq S]
    {J : JumpSystem S B} {ℓ : J.Schedule} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ → Ω → S} (h : RawChain ℓ μ X)

include h

theorem rank_bound (D : Finset ℝ) (a b : ℝ) (hab : a ≤ b)
    (hD : (↑D : Set ℝ) ⊆ Set.Icc a b) :
    ∃ N : Ω → ℕ, Integrable (fun w => (N w:ℝ)) μ ∧
      (∫ w, (N w:ℝ) ∂μ) ≤ J.ceiling*(b-a) ∧
      ∀ w, Ranked (fun t => X t w) D (N w) := by
  induction D using Finset.induction_on_max generalizing b with
  | h0 =>
    exact ⟨fun _ => 0,by simp,by simpa using mul_nonneg J.ceiling_nonneg (sub_nonneg.mpr hab),
      fun _ => ⟨fun _ => 0,by simp,by simp⟩⟩
  | step t D ht ih =>
    rcases D.eq_empty_or_nonempty with rfl|hne
    · exact ⟨fun _ => 0,by simp,by simpa using mul_nonneg J.ceiling_nonneg (sub_nonneg.mpr hab),
        fun w => Ranked.singleton _ t⟩
    let s := D.max' hne
    have hs : s ∈ D := D.max'_mem hne
    have hst := ht s hs
    have htb := (hD (mem_insert_self t D)).2
    have has := (hD (mem_insert_of_mem hs)).1
    have hsub : (↑D : Set ℝ) ⊆ Set.Icc a s := fun u hu =>
      ⟨(hD (mem_insert_of_mem hu)).1,D.le_max' u hu⟩
    obtain ⟨N,hi,hb,hr⟩ := ih s has hsub
    refine ⟨fun w => N w + changed (X s w) (X t w),?_,?_,fun w =>
      (hr w).insert_max hs (fun u hu => D.le_max' u hu) hst⟩
    · simp only [Nat.cast_add]; exact hi.add (h.change_int s t)
    · simp only [Nat.cast_add]
      rw [integral_add hi (h.change_int s t)]
      linarith [h.change_estimate hst.le,mul_le_mul_of_nonneg_left htb J.ceiling_nonneg]

theorem rank_tail (D : Finset ℝ) (a b : ℝ) (hab : a ≤ b)
    (hD : (↑D : Set ℝ) ⊆ Set.Icc a b) (n : ℕ) :
    (n:ℝ)*μ.real {w | ¬Ranked (fun t => X t w) D n} ≤ J.ceiling*(b-a) := by
  obtain ⟨N,hi,hb,hr⟩ := h.rank_bound D a b hab hD
  have he := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    hi n
  apply le_trans _ (he.trans hb)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_
  intro w hw
  have hn : ¬N w ≤ n := fun hn => hw ((hr w).mono hn)
  change (n:ℝ) ≤ (N w:ℝ)
  exact Nat.cast_le.mpr (le_of_not_ge hn)

theorem changes_tail {U : Set ℝ} (hU : U.Countable) {a b : ℝ} (hab : a ≤ b)
    (hD : U ⊆ Set.Icc a b) {n : ℕ} (hn : 0 < n) :
    μ.real {w | ¬FiniteChanges (fun t => X t w) U n} ≤ J.ceiling*(b-a)/n := by
  letI : Countable U := hU.to_subtype
  let bad (D : Finset U) := {w | ¬Ranked (fun t => X t w) (D.image Subtype.val) n}
  have hd : Monotone bad := by
    intro D E he w hw hr
    exact hw (hr.subset (image_mono Subtype.val he))
  have hs : {w | ¬FiniteChanges (fun t => X t w) U n} ⊆ ⋃ D, bad D := by
    intro w hw
    by_contra hh
    apply hw
    intro D hsub
    let E := D.attach.image (fun t => (⟨t.val,hsub t.property⟩ : U))
    have he : D ⊆ E.image Subtype.val := by
      intro t ht
      exact mem_image.mpr ⟨⟨t,hsub ht⟩,
        mem_image.mpr ⟨⟨t,ht⟩,mem_attach _ _,rfl⟩,rfl⟩
    exact (not_not.mp (fun h' => hh (Set.mem_iUnion.mpr ⟨E,h'⟩)) :
      Ranked (fun t => X t w) (E.image Subtype.val) n).subset he
  apply (measureReal_mono hs).trans
  have hnd : (0:ℝ) < n := by positivity
  have h0 := mul_nonneg J.ceiling_nonneg (sub_nonneg.mpr hab)
  rw [measureReal_def,← ENNReal.toReal_ofReal (div_nonneg h0 hnd.le),
    ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top,hd.measure_iUnion]
  apply iSup_le; intro D
  have hu : (↑(D.image Subtype.val) : Set ℝ) ⊆ Set.Icc a b := by
    intro t ht
    obtain ⟨s,_,rfl⟩ := mem_image.mp ht
    exact hD s.property
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (div_nonneg h0 hnd.le),le_div_iff₀' hnd]
  exact h.rank_tail _ a b hab hu n

theorem changes_ae {U : Set ℝ} (hU : U.Countable) {a b : ℝ} (hab : a ≤ b)
    (hD : U ⊆ Set.Icc a b) :
    ∀ᵐ w ∂μ, ∃ n, FiniteChanges (fun t => X t w) U n := by
  let bad := {w | ¬ ∃ n, FiniteChanges (fun t => X t w) U n}
  rw [ae_iff,← measureReal_eq_zero_iff]
  change μ.real bad = 0
  by_contra ha
  have hp := lt_of_le_of_ne measureReal_nonneg (Ne.symm ha)
  obtain ⟨n,hn⟩ := exists_nat_gt (J.ceiling*(b-a)/μ.real bad)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt
    (div_nonneg (mul_nonneg J.ceiling_nonneg (sub_nonneg.mpr hab)) hp.le) hn
  have he := h.changes_tail hU hab hD (n := n) (by exact_mod_cast hn')
  have hs : bad ⊆ {w | ¬FiniteChanges (fun t => X t w) U n} := fun w hw e => hw ⟨n,e⟩
  have hl := (le_div_iff₀ hn').mp ((measureReal_mono hs).trans he)
  linarith [(div_lt_iff₀ hp).mp hn]

end Kawasaki.JumpSystem.RawChain
