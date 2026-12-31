import Kawasaki.SpectralSpread

/-! Inserting one exceptional factor anywhere in a walk, with a monotone telescoping bound for filter errors. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Chaos
variable {N m : ℕ} {u v w f : Grid N → ℝ} {η L B J : ℝ}

theorem test_pair (w u f : Grid N → ℝ) (x : Grid N) :
    testWalk (freqConv w u) f x = testWalk w (testWalk u f) x := by
  unfold testWalk freqConv
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← Equiv.sum_comp (Equiv.addRight k) (fun y => w k * u (y-k) * f (x+y)),mul_sum]
  apply sum_congr rfl
  intro y _
  simp [add_comm y k,add_assoc,mul_assoc]

theorem test_comm (u w f : Grid N → ℝ) (x : Grid N) :
    testWalk u (testWalk w f) x = testWalk w (testWalk u f) x := by
  simp only [testWalk,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [add_right_comm,mul_left_comm]

theorem walk_factor (w u f : Grid N → ℝ) (m : ℕ) :
    testWalk u (walk w f m) = testWalk (spread w u m) f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext x
    rw [spread,test_pair,← ih]
    exact test_comm _ _ _ _

theorem walk_test (w f : Grid N → ℝ) (m : ℕ) :
    walk w f (m+1) = testWalk (spread w w m) f := walk_factor _ _ _ _

theorem walk_mono (hw : ∀ k, 0 ≤ w k) (hl : ∀ k, w k ≤ v k) (hf : ∀ k, 0 ≤ f k)
    (m : ℕ) (x : Grid N) : walk w f m x ≤ walk v f m x := by
  induction m generalizing x with
  | zero => exact le_rfl
  | succ m ih =>
    exact sum_le_sum fun i _ => mul_le_mul (hl i) (ih _) (walk_nonneg hw hf _ _)
      ((hw i).trans (hl i))

theorem walk_insert (hv : ∀ k, 0 ≤ v k) (hl : ∀ k, v k ≤ w k) (hf : ∀ k, 0 ≤ f k)
    (hu : ∀ k, w k - v k ≤ u k) (m : ℕ) (x : Grid N) :
    walk w f (m+1) x - walk v f (m+1) x ≤
      (m+1:ℝ)*testWalk (spread w u m) f x := by
  have hw (i) := (hv i).trans (hl i)
  induction m generalizing x with
  | zero =>
    simp only [walk,Nat.cast_zero,zero_add,_root_.one_mul,spread,testWalk,← sum_sub_distrib]
    exact sum_le_sum fun i _ => by rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (hu i) (hf _)
  | succ m ih =>
    rw [walk,walk,← sum_sub_distrib]
    let A y := walk w f (m+1) y
    let E y := testWalk (spread w u m) f y
    have h (k) : w k * A (x+k) - v k * walk v f (m+1) (x+k) ≤
        u k * A (x+k) + (m+1:ℝ)*(w k * E (x+k)) := by
      have hp : 0 ≤ A (x+k) := walk_nonneg hw hf _ _
      have hq : 0 ≤ A (x+k) - walk v f (m+1) (x+k) :=
        sub_nonneg.mpr (walk_mono hv hl hf _ _)
      have hr := mul_le_mul (hl k) (ih (x+k)) hq (hw k)
      dsimp only [A,E] at *
      linarith only [hr,mul_le_mul_of_nonneg_right (hu k) hp]
    refine (sum_le_sum (s := univ) fun k _ => h k).trans_eq ?_
    rw [sum_add_distrib,← mul_sum]
    change testWalk u (walk w f (m+1)) x + _ * testWalk w (testWalk (spread w u m) f) x = _
    rw [walk_factor,← test_pair,← spread]
    push_cast
    ring

end Kawasaki.Chaos

