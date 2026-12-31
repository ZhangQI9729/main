import Kawasaki.ACRate

/-! The finite-jump Itô formula by induction on the last jump.
The initial continuous value is -A(a). -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {a b r t : ℝ} {A q φ dφ : ℝ → ℝ} {D : Finset ℝ}

def justBefore (D : Finset ℝ) (y A : ℝ → ℝ) (t : ℝ) :=
  (∑ r ∈ D with r < t, y r) - A t

theorem justBefore_insert (y A : ℝ → ℝ) (ht : t ≤ r) :
    justBefore (insert r D) y A t = justBefore D y A t := by
  rw [justBefore,justBefore,filter_insert,if_neg ht.not_gt]

theorem justBefore_full (y A : ℝ → ℝ) (ht : ∀ r ∈ D, r < t) :
    justBefore D y A t = ∑ r ∈ D, y r - A t := by
  rw [justBefore,filter_true_of_mem ht]

theorem finite_ito (y : ℝ → ℝ) (hf : ∀ x, HasDerivAt φ (dφ x) x)
    (hd : Continuous dφ) (hab : a ≤ b) (hA : ACRate A q a b)
    (hD : ∀ r ∈ D, r ∈ Set.Ioc a b) :
    IntervalIntegrable (fun t => dφ (justBefore D y A t) * q t) volume a b ∧
    φ ((∑ r ∈ D, y r) - A b) - φ (0 - A a) =
      (∑ r ∈ D, (φ (justBefore D y A r + y r) - φ (justBefore D y A r))) -
        ∫ t in a..b, dφ (justBefore D y A t) * q t := by
  induction D using Finset.induction_on_max generalizing b with
  | h0 =>
    have he := hA.chain hf hd 0
    simp only [justBefore,filter_empty,sum_empty,zero_sub] at he ⊢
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
    let U := ∑ t ∈ D, y t
    let W := y r + U
    obtain ⟨hj,hg⟩ := h2.chain hf hd W
    let v (t : ℝ) := dφ (justBefore (insert r D) y A t)*q t
    have hl : Set.EqOn (fun t => dφ (justBefore D y A t)*q t) v (Set.uIoc a r) := by
      rw [Set.uIoc_of_le har]
      intro t ht
      simp only [v,justBefore_insert y A ht.2]
    have hu : Set.EqOn (fun t => dφ (W-A t)*q t) v (Set.uIoc r b) := by
      rw [Set.uIoc_of_le hrb]
      intro t ht
      have hlt : ∀ u ∈ insert r D, u < t := by
        intro u h
        rcases mem_insert.mp h with h|h
        · exact h ▸ ht.1
        exact (hr u h).trans ht.1
      simp only [v,justBefore_full y A hlt,sum_insert hn,W,U]
    have hi' := IntervalIntegrable.congr hl hi
    have hj' := IntervalIntegrable.congr hu hj
    refine ⟨hi'.trans hj',?_⟩
    have hs : (∑ t ∈ D, (φ (justBefore (insert r D) y A t + y t) - φ (justBefore (insert r D) y A t))) =
        ∑ t ∈ D, (φ (justBefore D y A t + y t) - φ (justBefore D y A t)) :=
      sum_congr rfl fun t ht => by rw [justBefore_insert y A (hr t ht).le]
    have hli := intervalIntegral.integral_congr_ae (μ := volume) (Eventually.of_forall fun t ht => hl ht)
    have hui := intervalIntegral.integral_congr_ae (μ := volume) (Eventually.of_forall fun t ht => hu ht)
    rw [sum_insert hn,sum_insert hn,hs,justBefore_insert y A (le_refl r),justBefore_full y A hr,
      ← intervalIntegral.integral_add_adjacent_intervals hi' hj',← hli,← hui,hg]
    dsimp only [W,U]
    rw [show (∑ t ∈ D, y t) - A r + y r = y r + (∑ t ∈ D, y t) - A r by ring]
    linarith

end Kawasaki.JumpSystem

