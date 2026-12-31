import Kawasaki.Schedule

/-! Existence of a common expectation satisfying all finite collections
of marginal and Markov constraints, by adjoining the latest time. -/
open Finset
noncomputable section
namespace Kawasaki.JumpSystem

structure Atoms (S : Type) where
  idx : Type
  [fin : Fintype idx]
  p : idx → ℝ
  w : idx → ℝ → S
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

attribute [instance] Atoms.fin
namespace Atoms
variable {S B : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
  (ℓ : J.Schedule) (A : Atoms S)

def avg (H : (ℝ → S) → ℝ) := ∑ i, A.p i * H (A.w i)

def first (t : ℝ) : Atoms S where
  idx := S
  p := ℓ.mass t
  w := fun x _ => x
  nonneg := ℓ.nonneg t
  total := ℓ.total t

theorem start (t : ℝ) : OnTimes ℓ {t} (first ℓ t).avg where
  marginal s hs f := by rw [mem_singleton.mp hs]; rfl
  markov s hs u hu hsu := by
    rw [mem_singleton.mp hs,mem_singleton.mp hu] at hsu
    exact False.elim (lt_irrefl t hsu)

variable [DecidableEq S] {r t : ℝ}

def extend (hrt : r ≤ t) : Atoms S where
  idx := A.idx × S
  p e := A.p e.1 * J.transition (ℓ.clock t-ℓ.clock r) (A.w e.1 r) e.2
  w e := Function.update (A.w e.1) t e.2
  nonneg e := mul_nonneg (A.nonneg _) (J.transition_nonneg (sub_nonneg.mpr (ℓ.mono hrt)) _ _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,J.transition_sum,mul_one,A.total]

theorem ignore_last (hrt : r ≤ t) {H : (ℝ → S) → ℝ}
    (hH : ∀ w x, H (Function.update w t x) = H w) :
    (extend ℓ A hrt).avg H = A.avg H := by
  change (∑ e : A.idx × S, A.p e.1 * J.transition (ℓ.clock t-ℓ.clock r) (A.w e.1 r) e.2 *
    H (Function.update (A.w e.1) t e.2)) = _
  rw [Fintype.sum_prod_type]
  simp only [hH,← sum_mul,← mul_sum,J.transition_sum,mul_one,avg]

theorem include_last (hrt : r ≤ t) {H : (ℝ → S) → ℝ}
    (hH : ∀ w x, H (Function.update w t x) = H w) (f : S → ℝ) :
    (extend ℓ A hrt).avg (fun w => H w*f (w t)) =
      A.avg (fun w => H w*J.P (ℓ.clock t-ℓ.clock r) f (w r)) := by
  change (∑ e : A.idx × S, A.p e.1 * J.transition (ℓ.clock t-ℓ.clock r) (A.w e.1 r) e.2 *
    (H (Function.update (A.w e.1) t e.2) * f (Function.update (A.w e.1) t e.2 t))) = _
  rw [Fintype.sum_prod_type]
  simp only [hH,Function.update_self,avg]
  apply sum_congr rfl; intro i _
  rw [← J.transition_apply,mul_sum,mul_sum]
  exact sum_congr rfl fun x _ => by ring

variable {ℓ A} {D : Finset ℝ}
theorem extend_times (h : OnTimes ℓ D A.avg) (hr : r ∈ D) (ha : ∀ u ∈ D, u ≤ r)
    (hrt : r < t) : OnTimes ℓ (insert t D) (extend ℓ A hrt.le).avg where
  marginal u hu f := by
    rcases mem_insert.mp hu with rfl | hu
    · have hi := include_last ℓ A hrt.le (H := fun _ => 1) (fun _ _ => rfl) f
      simp only [one_mul] at hi
      rw [hi,h.marginal r hr,ℓ.evolve r u hrt.le]
    · apply (ignore_last ℓ A hrt.le ?_).trans (h.marginal u hu f)
      intro w x
      rw [Function.update_of_ne ((ha u hu).trans_lt hrt).ne]
  markov s hs u hu hsu H hH f := by
    have hut : u ≤ t := (mem_insert.mp hu).elim Eq.le fun h' => ((ha u h').trans_lt hrt).le
    have hst := hsu.trans_le hut
    have hs' := (mem_insert.mp hs).resolve_left hst.ne
    have hH' : OnPast D s H := by
      intro w v he
      apply hH
      intro z hz hzs
      exact he z ((mem_insert.mp hz).resolve_left (hzs.trans_lt hst).ne) hzs
    have Ht (w : ℝ → S) (x : S) : H (Function.update w t x) = H w :=
      hH' _ _ (fun z _ hz => Function.update_of_ne (hz.trans_lt hst).ne _ _)
    have he : ∀ g : S → ℝ, (extend ℓ A hrt.le).avg (fun w => H w*g (w s)) =
        A.avg (fun w => H w*g (w s)) := by
      intro g
      apply ignore_last
      intro w x
      rw [Ht,Function.update_of_ne hst.ne]
    rw [he]
    rcases mem_insert.mp hu with rfl|hu
    · rw [include_last ℓ A hrt.le Ht f,h.markov_le hs' hr (ha s hs') hH']
      simp only [J.chapman,show ℓ.clock r-ℓ.clock s+(ℓ.clock u-ℓ.clock r) =
        ℓ.clock u-ℓ.clock s by ring]
    · apply (ignore_last ℓ A hrt.le ?_).trans (h.markov s hs' u hu hsu H hH' f)
      intro w x
      rw [Ht,Function.update_of_ne ((ha u hu).trans_lt hrt).ne]

theorem realize (ℓ : J.Schedule) (D : Finset ℝ) : ∃ A : Atoms S, OnTimes ℓ D A.avg := by
  induction D using Finset.induction_on_max with
  | h0 => exact ⟨first ℓ 0,(start ℓ 0).subset (empty_subset _)⟩
  | step t D ht ih =>
    rcases D.eq_empty_or_nonempty with rfl|hne
    · exact ⟨first ℓ t,start ℓ t⟩
    obtain ⟨A,h⟩ := ih
    have hmax := D.max'_mem hne
    exact ⟨_,extend_times h hmax (fun u hu => D.le_max' u hu) (ht _ hmax)⟩

end Atoms
end Kawasaki.JumpSystem
