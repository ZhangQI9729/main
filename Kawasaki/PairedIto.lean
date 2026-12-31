import Kawasaki.JumpLimits

/-! The chain rule with a second, purely discontinuous, finite-variation coordinate. Both coordinates jump at the same times. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {a b r t : ℝ} {A q : ℝ → ℝ} {φ dφ : ℝ → ℝ → ℝ} {D : Finset ℝ}

theorem paired_ito (y z : ℝ → ℝ) (hf : ∀ x v, HasDerivAt (fun u => φ u v) (dφ x v) x)
    (hd : ∀ v, Continuous (fun x => dφ x v)) (hab : a ≤ b) (hA : ACRate A q a b)
    (hD : ∀ r ∈ D, r ∈ Set.Ioc a b) :
    IntervalIntegrable (fun t => dφ (justBefore D y A t) (justBefore D z 0 t)*q t) volume a b ∧
    φ ((∑ r ∈ D, y r) - A b) (∑ r ∈ D, z r) - φ (0-A a) 0 =
      (∑ r ∈ D, (φ (justBefore D y A r + y r) (justBefore D z 0 r + z r) -
        φ (justBefore D y A r) (justBefore D z 0 r))) -
        ∫ t in a..b, dφ (justBefore D y A t) (justBefore D z 0 t) * q t := by
  induction D using Finset.induction_on_max generalizing b with
  | h0 =>
    have he := hA.chain (fun x => hf x 0) (hd 0) 0
    simp only [justBefore,filter_empty,sum_empty,Pi.zero_apply,zero_sub,neg_zero] at he ⊢
    exact ⟨he.1,by rw [he.2]; ring⟩
  | step r D hr ih =>
    have hn : r ∉ D := fun he => (hr r he).false
    have hr' := hD r (mem_insert_self _ _)
    have har := hr'.1.le
    have hrb := hr'.2
    have h1 := hA.mono (s := a) (t := r) (by
      rw [Set.uIcc_of_le har,Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_right hrb)
    have h2 := hA.mono (s := r) (t := b) (by
      rw [Set.uIcc_of_le hrb,Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_left har)
    obtain ⟨hi,he⟩ := ih har h1 (fun t ht => ⟨(hD t (mem_insert_of_mem ht)).1,(hr t ht).le⟩)
    let W := y r + ∑ t ∈ D, y t
    let V := z r + ∑ t ∈ D, z t
    obtain ⟨hj,hg⟩ := h2.chain (fun x => hf x V) (hd V) W
    let v (t : ℝ) := dφ (justBefore (insert r D) y A t) (justBefore (insert r D) z 0 t)*q t
    have hl : Set.EqOn (fun t => dφ (justBefore D y A t) (justBefore D z 0 t)*q t) v
        (Set.uIoc a r) := by
      rw [Set.uIoc_of_le har]
      intro t ht
      simp only [v,justBefore_insert y A ht.2,justBefore_insert z 0 ht.2]
    have hu : Set.EqOn (fun t => dφ (W-A t) V*q t) v (Set.uIoc r b) := by
      rw [Set.uIoc_of_le hrb]
      intro t ht
      have hlt : ∀ u ∈ insert r D, u < t := by
        intro u h
        rcases mem_insert.mp h with h|h
        · exact h ▸ ht.1
        exact (hr u h).trans ht.1
      simp only [v,justBefore_full y A hlt,justBefore_full z 0 hlt,Pi.zero_apply,
        sub_zero,sum_insert hn,W,V]
    have hi' := IntervalIntegrable.congr hl hi
    have hj' := IntervalIntegrable.congr hu hj
    refine ⟨hi'.trans hj',?_⟩
    have hli := intervalIntegral.integral_congr_ae (μ := volume) (Eventually.of_forall fun t ht => hl ht)
    have hui := intervalIntegral.integral_congr_ae (μ := volume) (Eventually.of_forall fun t ht => hu ht)
    rw [sum_insert hn,sum_insert hn,sum_insert hn,justBefore_insert y A (le_refl r),
      justBefore_insert z 0 (le_refl r),justBefore_full y A hr,justBefore_full z 0 hr,
      Pi.zero_apply,sub_zero,← intervalIntegral.integral_add_adjacent_intervals hi' hj',
      ← hli,← hui,hg]
    have hs : (∑ t ∈ D, (φ (justBefore (insert r D) y A t + y t) (justBefore (insert r D) z 0 t + z t) -
        φ (justBefore (insert r D) y A t) (justBefore (insert r D) z 0 t))) =
        ∑ t ∈ D, (φ (justBefore D y A t + y t) (justBefore D z 0 t + z t) -
          φ (justBefore D y A t) (justBefore D z 0 t)) :=
      sum_congr rfl fun t ht => by
        rw [justBefore_insert y A (hr t ht).le,justBefore_insert z 0 (hr t ht).le]
    rw [hs,show (∑ t ∈ D, y t) - A r + y r = W - A r by unfold W; ring,
      show (∑ t ∈ D, z t) + z r = V by unfold V; ring]
    dsimp only [W,V]
    linarith


theorem StepPath.paired {S : Type} {X : ℝ → S} (h : StepPath X)
    (y z : ℝ → ℝ) (hf : ∀ x v, HasDerivAt (fun u => φ u v) (dφ x v) x)
    (hd : ∀ v, Continuous (fun x => dφ x v)) (hab : a ≤ b) (hA : ACRate A q a b) :
    φ (h.jumpSum a b y - A b) (h.jumpSum a b z) - φ (0-A a) 0 =
      h.jumpSum a b (fun r =>
        φ (h.beforeSum a r y - A r + y r) (h.beforeSum a r z + z r) -
          φ (h.beforeSum a r y - A r) (h.beforeSum a r z)) -
        ∫ t in Set.Ioc a b, dφ (h.beforeSum a t y - A t) (h.beforeSum a t z) * q t := by
  have he := (paired_ito y z hf hd hab hA
    (D := h.jumps a b) (fun _ ht => (h.mem_jumps.mp ht).1)).2
  rw [StepPath.jumpSum,StepPath.jumpSum,he,intervalIntegral.integral_of_le hab]
  apply congrArg₂ (· - ·)
  · refine sum_congr rfl fun t ht => ?_
    have ht' := (h.mem_jumps.mp ht).1.2
    rw [h.justBefore_eq _ _ ht',h.justBefore_eq _ _ ht',Pi.zero_apply,sub_zero]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [h.justBefore_eq _ _ ht.2,Pi.zero_apply,sub_zero]

end Kawasaki.JumpSystem

