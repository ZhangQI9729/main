import Kawasaki.PathSeparable

/-! Telescope time distortions along a rapidly Cauchy sequence of paths. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T r s : ℝ} {E : Type} [MetricSpace E]
abbrev Clock (T : ℝ) := Window T ≃o Window T

def radius (n : ℕ) := (1/2 : ℝ)^n

def decrement (n : ℕ) := radius n - radius (n+1)

theorem radius_pos (n) : 0 < radius n := by unfold radius; positivity

theorem decrement_pos (n) : 0 < decrement n := by
  rw [decrement,radius,radius,pow_succ]
  linarith [show 0 < (1/2 : ℝ)^n by positivity]

theorem radius_zero : Tendsto radius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def clock (e : ℕ → Clock T) : ℕ → Clock T
  | 0 => OrderIso.refl _
  | n+1 => (clock e n).trans (e n)

variable {e : ℕ → Clock T} (he : ∀ n, Control (e n) (decrement n))

include he in
theorem clock_diff (n m : ℕ) (hn : n ≤ m) :
    Control ((clock e n).symm.trans (clock e m)) (radius n - radius m) := by
  induction m,hn using Nat.le_induction with
  | base =>
    rw [sub_self,OrderIso.symm_trans_self]
    exact Control.id _
  | succ m _ ih =>
    have h := ih.trans (he m)
    rw [decrement,sub_add_sub_cancel] at h
    exact h

include he in
theorem clock_tail (n m : ℕ) (hn : n ≤ m) :
    Control ((clock e n).symm.trans (clock e m)) (radius n) :=
  (clock_diff he n m hn).mono (sub_le_self _ (radius_pos _).le)

theorem field_diff {f : ℕ → DPath T E}
    (hf : ∀ n t, dist (f n t) (f (n+1) (e n t)) ≤ decrement n)
    (x : Window T) (n m : ℕ) (hn : n ≤ m) :
    dist (f n (clock e n x)) (f m (clock e m x)) ≤ radius n := by
  suffices dist (f n (clock e n x)) (f m (clock e m x)) ≤ radius n - radius m from
    this.trans (sub_le_self _ (radius_pos _).le)
  induction m,hn using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    refine (dist_triangle _ (f m (clock e m x)) _).trans
      ((add_le_add ih (hf m (clock e m x))).trans_eq ?_)
    rw [decrement,sub_add_sub_cancel]

theorem rapid_limit [CompleteSpace E] {x : ℕ → E}
    (hx : ∀ n m, n ≤ m → dist (x n) (x m) ≤ radius n) :
    ∃ y, Tendsto x atTop (𝓝 y) ∧ ∀ n, dist (x n) y ≤ radius n := by
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' radius hx radius_zero)
  exact ⟨y,hy,fun n => le_of_tendsto (tendsto_const_nhds.dist hy)
    (Eventually.mono (eventually_ge_atTop n) (hx n))⟩

end Kawasaki.DPath

