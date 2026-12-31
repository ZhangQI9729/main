import Kawasaki.ChangeProbability

/-! A finite upper bound on the number of changes on every finite
subset of a dense set gives both one-sided limits. For each finite
subset we use an integer-valued rank which increases at every change. -/
open Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S : Type} {D E : Finset ℝ} {U : Set ℝ} {n : ℕ} {w : ℝ → S}

def Ranked (w : ℝ → S) (D : Finset ℝ) (n : ℕ) : Prop :=
  ∃ r : ℝ → ℕ, (∀ t ∈ D, r t ≤ n) ∧
    ∀ a ∈ D, ∀ b ∈ D, a ≤ b → r a ≤ r b ∧ (w a ≠ w b → r a < r b)

def FiniteChanges (w : ℝ → S) (U : Set ℝ) (n : ℕ) : Prop :=
  ∀ D : Finset ℝ, (↑D : Set ℝ) ⊆ U → Ranked w D n

theorem Ranked.subset (h : Ranked w D n) (hD : E ⊆ D) : Ranked w E n := by
  obtain ⟨r,hr,he⟩ := h
  exact ⟨r,fun t ht => hr t (hD ht),fun s hs t ht => he s (hD hs) t (hD ht)⟩

theorem Ranked.mono (h : Ranked w D n) {m : ℕ} (h' : n ≤ m) : Ranked w D m := by
  obtain ⟨r,hr,he⟩ := h
  exact ⟨r,fun t ht => (hr t ht).trans h',he⟩

theorem Ranked.singleton (w : ℝ → S) (t : ℝ) : Ranked w {t} 0 := by
  refine ⟨fun _ => 0,fun _ _ => le_rfl,?_⟩
  intro a ha b hb _
  rw [mem_singleton.mp ha,mem_singleton.mp hb]
  simp

theorem Ranked.insert_max [DecidableEq S] (h : Ranked w D n) {s t : ℝ}
    (hs : s ∈ D) (ht : ∀ r ∈ D, r ≤ s) (hst : s < t) :
    Ranked w (insert t D) (n + changed (w s) (w t)) := by
  obtain ⟨r,hr,he⟩ := h
  let m := n + changed (w s) (w t)
  let r' := Function.update r t m
  have h1 (z : ℝ) (hz : z ∈ D) : r' z = r z :=
    Function.update_of_ne ((ht z hz).trans_lt hst).ne _ _
  have h2 : r' t = m := Function.update_self _ _ _
  refine ⟨r',?_,?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact h2.le
    · rw [h1 _ hz]
      exact (hr z hz).trans (Nat.le_add_right _ _)
  intro a ha' b hb' hab
  rcases mem_insert.mp ha' with rfl|ha
  · have hba : b = a := (mem_insert.mp hb').resolve_right fun hf =>
      ((ht b hf).trans_lt hst).not_ge hab
    rw [hba]; simp
  rw [h1 a ha]
  rcases mem_insert.mp hb' with rfl|hb
  · rw [h2]
    refine ⟨(hr a ha).trans (Nat.le_add_right _ _),?_⟩
    intro hw
    by_cases hsb : w s = w b
    · have hu := (he a ha s hs (ht a ha)).2 (by rwa [hsb])
      exact hu.trans_le ((hr s hs).trans (Nat.le_add_right _ _))
    · simp only [m,changed,hsb,if_false]
      exact Nat.lt_succ_of_le (hr _ ha)
  · rw [h1 b hb]
    exact he a ha b hb hab

theorem FiniteChanges.shrink (h : FiniteChanges w U n) {a b : ℝ}
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≤ b) (hw : w a ≠ w b) :
    0 < n ∧ FiniteChanges w (U ∩ Set.Iio a) (n-1) := by
  have hh (D : Finset ℝ) (hD : (↑D : Set ℝ) ⊆ U ∩ Set.Iio a) :
      0 < n ∧ Ranked w D (n-1) := by
    have H : (↑(insert a (insert b D)) : Set ℝ) ⊆ U := by
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact ha
      rcases mem_insert.mp ht with rfl|ht
      · exact hb
      exact (hD ht).1
    obtain ⟨r,hr,he⟩ := h _ H
    have ha' : a ∈ insert a (insert b D) := by simp
    have hb' : b ∈ insert a (insert b D) := by simp
    have hlt := ((he a ha' b hb' hab).2 hw).trans_le (hr _ hb')
    have hsub : D ⊆ insert a (insert b D) :=
      (subset_insert _ _).trans (subset_insert _ _)
    exact ⟨by omega,r,fun t ht => by
      have := (he t (hsub ht) a ha' (le_of_lt (hD ht).2)).1
      omega,fun s hs t ht => he s (hsub hs) t (hsub ht)⟩
  exact ⟨(hh ∅ (by simp)).1,fun D hD => (hh D hD).2⟩

theorem FiniteChanges.reflect (h : FiniteChanges w U n) :
    FiniteChanges (fun t => w (-t)) ((fun t : ℝ => -t) ⁻¹' U) n := by
  intro D hD
  have he : (↑(D.image Neg.neg) : Set ℝ) ⊆ U := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact hD hs
  obtain ⟨r,hr,hm⟩ := h _ he
  have hi (a) (ha : a ∈ D) : -a ∈ D.image Neg.neg := mem_image_of_mem _ ha
  refine ⟨fun t => n - r (-t),fun _ _ => Nat.sub_le _ _,?_⟩
  intro a ha b hb hab
  have hx := hm (-b) (hi b hb) (-a) (hi a ha) (neg_le_neg hab)
  have hn := hr (-a) (hi a ha)
  exact ⟨Nat.sub_le_sub_left hx.1 _,fun hw => by
    have := hx.2 (Ne.symm hw)
    dsimp only
    omega⟩

theorem FiniteChanges.right (h : FiniteChanges w U n) (t : ℝ) :
    ∃ u > t, ∃ z : S, ∀ r ∈ U, t < r → r < u → w r = z := by
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases he : ∃ a ∈ U, ∃ b ∈ U, t < a ∧ a ≤ b ∧ w a ≠ w b
    · obtain ⟨a,ha,b,hb,ht,hab,hw⟩ := he
      obtain ⟨hn,h'⟩ := h.shrink ha hb hab hw
      obtain ⟨u,hu,z,hz⟩ := ih (n-1) (by omega) h'
      exact ⟨min a u,lt_min ht hu,z,fun r hr htr hru =>
        hz r ⟨hr,(lt_min_iff.mp hru).1⟩ htr (lt_min_iff.mp hru).2⟩
    refine ⟨t+1,by linarith,?_⟩
    by_cases h' : ∃ s ∈ U, t < s
    · obtain ⟨s,hs,ht⟩ := h'
      refine ⟨w s,fun r hr htr _ => ?_⟩
      by_contra hne
      rcases le_total r s with hrs|hsr
      · exact he ⟨r,hr,s,hs,htr,hrs,hne⟩
      · exact he ⟨s,hs,r,hr,ht,hsr,Ne.symm hne⟩
    · exact ⟨w t,fun r hr htr _ => (h' ⟨r,hr,htr⟩).elim⟩

theorem FiniteChanges.left (h : FiniteChanges w U n) (t : ℝ) :
    ∃ u < t, ∃ z : S, ∀ r ∈ U, u < r → r < t → w r = z := by
  obtain ⟨u,hu,z,hz⟩ := h.reflect.right (-t)
  refine ⟨-u,by linarith,z,fun r hr hur hrt => ?_⟩
  simpa using hz (-r) (by simpa using hr) (by linarith) (by linarith)

end Kawasaki.JumpSystem
