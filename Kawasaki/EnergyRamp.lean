import Kawasaki.EnergyChannelLaw

/-! The clipped linear ramp of a rectangular time pulse. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}

open BrownianTimes

def spanTime (a b t : ℝ) := min b t - min a t

theorem span_cont (a b : ℝ) : Continuous (spanTime a b) :=
  (continuous_const.min continuous_id).sub (continuous_const.min continuous_id)
theorem span_start (ha : 0 ≤ a) (hab : a ≤ b) : spanTime a b 0 = 0 := by
  simp [spanTime,min_eq_right ha,min_eq_right (ha.trans hab)]

def pulse (T : ℝ) (a b : ℝ) (p : Phase) : Noise T :=
  fun i => ⟨fun t => push p (spanTime a b t) i,
    (((span_cont a b).comp continuous_subtype_val).mul continuous_const).mul continuous_const⟩

theorem pulse_eval (a b : ℝ) (p : Phase) (i : RealMode) (t : Window T) :
    pulse T a b p i t = push p (spanTime a b t) i := rfl

def paidUntil (σ a b : ℝ) (p : Phase) (B : RealMode → ℝ → W → ℝ) (t : ℝ) (w : W) :=
  weightStep σ p (spanTime a b t) (jointInc B (min a t) (min b t) w)

theorem paid_meas (h : DiagonalBracket P 𝓕 T B (fun i => σ*rate i)) (hp : Sparse p)
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : t ∈ Icc 0 T) :
    Measurable[𝓕 t] (paidUntil σ a b p B t) := by
  have he (i) : Measurable[𝓕 t] (inc (B i) (min a t) (min b t)) :=
    ((h.diag i).left.mart.inc_meas (le_min ha ht.1) (min_le_min hab le_rfl)
      ((min_le_right b t).trans ht.2)).mono (𝓕.mono (min_le_right b t)) le_rfl
  letI : MeasurableSpace W := 𝓕 t
  exact (weight_meas hp _ _).comp (measurable_pi_lambda _ he)

def tracks (S : Finset (Window T)) (a : ℝ) := last S ≤ a ∨ ∃ u ∈ S, u.val = a

theorem last_insert {S : Finset (Window T)} {u : Window T} (hu : ∀ t ∈ S, t < u) :
    last (insert u S) = u.val := by
  rw [last,dif_pos (Finset.insert_nonempty _ _)]
  congr 1
  apply le_antisymm
  · exact Finset.max'_le _ _ _ fun t ht =>
      (Finset.mem_insert.mp ht).elim (fun e => e.le) fun h => (hu t h).le
  exact Finset.le_max' _ u (Finset.mem_insert_self _ _)

theorem tracks.previous {S : Finset (Window T)} {u : Window T} (hu : ∀ t ∈ S, t < u)
    (h : tracks (insert u S) a) : tracks S a := by
  have hv := (last_le hu).2
  rcases h with h|⟨t,ht,rfl⟩
  · left; rw [last_insert hu] at h; exact hv.trans h
  rcases Finset.mem_insert.mp ht with rfl|hh
  · exact Or.inl hv
  exact Or.inr ⟨_,hh,rfl⟩

theorem tracks.align {S : Finset (Window T)} {u : Window T} (hu : ∀ t ∈ S, t < u)
    (h : tracks (insert u S) a) : u.val ≤ a ∨ a ≤ last S := by
  rcases h with h|⟨t,ht,rfl⟩
  · exact Or.inl ((last_insert hu).symm.trans_le h)
  rcases Finset.mem_insert.mp ht with rfl|hh
  · exact Or.inl le_rfl
  exact Or.inr (le_last (S := S) ⟨_,hh⟩)

end Kawasaki.Energy

