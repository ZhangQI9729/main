import Kawasaki.AuxIntegral

/-! A time-dependent observable on a finite-jump path. Off the jumps a
right derivative suffices. The integral uses the state just before the jump. -/
open MeasureTheory Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem.StepPath
variable {S : Type} {w : ℝ → S} (h : StepPath w) {a b : ℝ} {F G : S → ℝ → ℝ}
    (hF : ∀ x, Continuous (F x)) (hG : ∀ x, Continuous (G x))
    (hd : ∀ t, HasDerivWithinAt (F (w t)) (-G (w t) t) (Set.Ici t) t)
include hF hG hd

theorem moving_piece (hab : a ≤ b) (hn : ∀ r ∈ h.jumps a b, b ≤ r) :
    IntervalIntegrable (fun s => G (h.pre s) s) volume a b ∧
    F (w a) b - F (w a) a = -∫ s in a..b, G (h.pre s) s := by
  have hw (t : ℝ) (ht : t ∈ Set.Ioo a b) : w t = w a := by
    apply h.constant ht.1.le
    apply eq_empty_iff_forall_notMem.mpr
    intro r hr
    exact ht.2.not_ge ((hn r (h.jumps_subset le_rfl ht.2.le hr)).trans (h.mem_jumps.mp hr).1.2)
  have he : Set.EqOn (G (w a)) (fun s => G (h.pre s) s) (Set.uIoc a b) := by
    rw [Set.uIoc_of_le hab]
    intro s hs
    dsimp only
    rw [h.pre_eq hs.1 (z := w a) (fun r hr h' => hw r ⟨hr,h'.trans_le hs.2⟩)]
  refine ⟨IntervalIntegrable.congr he ((hG _).intervalIntegrable _ _),?_⟩
  have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab (hF (w a)).continuousOn
    (f' := fun t => -G (w a) t) (fun t ht => by
      have hd' := hd t
      rw [hw _ ht] at hd'
      exact hd'.mono Set.Ioi_subset_Ici_self) ((hG _).neg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_congr_ae (μ := volume) (Eventually.of_forall fun _ hx => he hx)] at hi
  exact hi.symm

theorem moving_ito (hab : a ≤ b) :
    IntervalIntegrable (fun t => G (h.pre t) t) volume a b ∧
    F (w b) b - F (w a) a = h.jumpSum a b (fun r => F (w r) r - F (h.pre r) r) -
      ∫ t in a..b, G (h.pre t) t := by
  rw [jumpSum]
  generalize hj : h.jumps a b = D
  induction D using Finset.induction_on_min generalizing a with
  | h0 =>
    rw [sum_empty,zero_sub,h.constant hab hj]
    exact h.moving_piece hF hG hd hab (by simp [hj])
  | step r D hr ih =>
    have hn : r ∉ D := fun he => (hr r he).false
    have hm := h.mem_jumps.mp (show r ∈ h.jumps a b by rw [hj]; simp)
    have har := hm.1.1.le
    have hrb := hm.1.2
    have hx : h.jumps a r = {r} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨h.mem_jumps.mpr ⟨⟨hm.1.1,le_rfl⟩,hm.2⟩,?_⟩
      intro t ht
      have hh := h.jumps_subset le_rfl hrb ht
      rw [hj,mem_insert] at hh
      exact hh.resolve_right (fun e => (hr t e).not_ge (h.mem_jumps.mp ht).1.2)
    have hy : h.jumps r b = D := by
      ext t
      have he := Finset.ext_iff.mp hj t
      simp only [mem_jumps,mem_insert] at he
      rw [mem_jumps]
      grind
    obtain ⟨hi,he⟩ := h.moving_piece hF hG hd har (by simp [hx])
    obtain ⟨hi',he'⟩ := ih hrb hy
    refine ⟨hi.trans hi',?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi hi',sum_insert hn,
      (h.pre_of_singleton hx).1]
    linarith

end Kawasaki.JumpSystem.StepPath
