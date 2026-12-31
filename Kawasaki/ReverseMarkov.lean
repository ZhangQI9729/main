import Kawasaki.FiniteObservation

/-! Reversal of the finite-dimensional Markov property at stationarity.
The argument eliminates future observations one by one; symmetry of
two-point probabilities alone is not used as a path-law assertion. -/
open MeasureTheory Finset
noncomputable section
namespace Kawasaki.JumpSystem.RawChain
variable {S B Ω : Type} [Fintype S] [Fintype B] [Nonempty S]
    {J : JumpSystem S B} {p : S → ℝ} {hsym : J.Symmetric p} {hp : ∀ x, 0 ≤ p x}
    {h1 : ∑ x, p x = 1} {m : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ → Ω → S}
    (h : RawChain (stationary hsym hp h1) μ X)
include h

theorem reverse_test {u s : ℝ} (hu : u ≤ s) (f : S → ℝ)
    (D : Finset ℝ) (hD : ∀ z ∈ D, s < z) (H : (ℝ → S) → ℝ) (hH : Reads (insert s D) H) :
    (∫ w, H (fun v => X v w)*f (X u w) ∂μ) =
      ∫ w, H (fun v => X v w)*J.P (s-u) f (X s w) ∂μ := by
  induction D using Finset.induction_on_max generalizing H with
  | h0 =>
    let g (x : S) := H (fun _ => x)
    have he (w : Ω) : H (fun v => X v w) = g (X s w) := by
      apply hH; intro r hr
      simp at hr; rw [hr]
    simp_rw [he]
    have hl := h.two_time hu f g
    have hr := h.marginal s (fun x => g x * J.P (s-u) f x)
    change (∫ w, g (X s w)*f (X u w) ∂μ) = _
    simp_rw [mul_comm (g (X s _)) (f (X u _))]
    rw [hl,hr]
    simp only [stationary,id_eq,← mul_assoc]
    exact hsym.semigroup _ _ _
  | step t D ht ih =>
    have hs := hD t (mem_insert_self _ _)
    have hD' (z) (hz : z ∈ D) := hD z (mem_insert_of_mem hz)
    let E := insert s D
    have hsE : s ∈ E := mem_insert_self _ _
    let r := E.max' ⟨s,hsE⟩
    have hr : r ∈ E := E.max'_mem _
    have hsr : s ≤ r := E.le_max' _ hsE
    have hrt : r < t := (mem_insert.mp hr).elim (fun e => e.trans_lt hs) (ht _)
    rw [insert_comm] at hH
    obtain ⟨G,hG,he⟩ := h.eliminate hr (fun z hz => E.le_max' z hz) hrt hH
    exact (he u (hu.trans hsr) f).trans
      ((ih hD' G hG).trans (he s hsr (J.P (s-u) f)).symm)

theorem reverse_raw (T : ℝ) :
    RawChain (stationary hsym hp h1) μ (fun t => X (T-t)) where
  event t x := h.event _ _
  laws D := by
    constructor
    · intro t _ f
      exact h.marginal (T-t) f
    · intro s _ t _ hst H hH f
      let E := (D.filter (· < s)).image (fun r => T-r)
      let G (w : ℝ → S) := H (fun t => w (T-t))
      have hE (z) (hz : z ∈ E) : T-s < z := by
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
        exact sub_lt_sub_left (mem_filter.mp hr).2 _
      have hG : Reads (insert (T-s) E) G := by
        intro w v he
        apply hH; intro r hr hle
        apply he
        rcases hle.eq_or_lt with rfl | hl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,hl⟩,rfl⟩)
      have he := h.reverse_test (sub_le_sub_left hst.le T) f E hE G hG
      rw [show T-s-(T-t) = t-s by ring] at he
      exact he

end Kawasaki.JumpSystem.RawChain
