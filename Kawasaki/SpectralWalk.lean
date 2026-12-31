import Kawasaki.ChaosMoment

/-! Iterated nonnegative convolution on the grid frequency group.
All bounds account for frequencies folded across the edge of the box. -/
open MeasureTheory ProbabilityTheory Filter Set Real Finset
open scoped ComplexConjugate Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Chaos
variable {N m p j J : ℕ} {W L B D V R : ℝ} {ρ : Plane → ℝ}
  {w w' f : Grid N → ℝ}

def walk (w f : Grid N → ℝ) : ℕ → Grid N → ℝ
  | 0, x => f x
  | m+1, x => ∑ k, w k * walk w f m (x+k)

theorem walk_nonneg (hw : ∀ k, 0 ≤ w k) (hf : ∀ k, 0 ≤ f k) (m : ℕ) (x : Grid N) :
    0 ≤ walk w f m x := by
  induction m generalizing x with
  | zero => exact hf x
  | succ m ih => exact sum_nonneg fun k _ => mul_nonneg (hw k) (ih _)

theorem walk_mass (w f : Grid N → ℝ) (m : ℕ) :
    ∑ x, walk w f m x = (∑ k, w k)^m * ∑ x, f x := by
  induction m with
  | zero => simp [walk]
  | succ m ih =>
    simp only [walk]
    rw [sum_comm]
    simp_rw [← mul_sum,show ∀ k, (∑ x, walk w f m (x+k)) = ∑ x, walk w f m x from
      fun k => Equiv.sum_comp (Equiv.addRight k) _,ih]
    rw [← sum_mul,pow_succ',mul_assoc]

theorem walk_bound (hw : ∀ k, 0 ≤ w k) (hf : ∀ k, f k ≤ 1)
    (hm : ∑ k, w k ≤ W) (m : ℕ) (x : Grid N) : walk w f m x ≤ W^m := by
  induction m generalizing x with
  | zero => rw [pow_zero]; exact hf x
  | succ m ih =>
    refine le_trans (sum_le_sum (s := univ) fun k _ =>
      mul_le_mul_of_nonneg_left (ih (x+k)) (hw k)) ?_
    have hn := (sum_nonneg (fun i _ => hw i)).trans hm
    rw [← sum_mul,pow_succ']
    exact mul_le_mul_of_nonneg_right hm (by positivity)

theorem walk_single (hw : ∀ k, 0 ≤ w k) (hf : ∀ k, 0 ≤ f k) (hm : ∑ k, w k ≤ W)
    {a : Grid N → ℝ} (ha : ∀ k, |a k| ≤ D) (hD : 0 ≤ D) (m : ℕ) (x : Grid N) :
    |∑ k, a k * walk w f m (x+k)| ≤ D * (W^m * ∑ k, f k) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ k, D * walk w f m (x+k))
  · exact sum_le_sum fun k _ => by
      rw [abs_mul,abs_of_nonneg (walk_nonneg hw hf _ _)]
      exact mul_le_mul_of_nonneg_right (ha k) (walk_nonneg hw hf _ _)
  rw [← mul_sum,show (∑ k, walk w f m (x+k)) = ∑ k, walk w f m k from
    Equiv.sum_comp (Equiv.addLeft x) _,walk_mass]
  gcongr
  · exact sum_nonneg fun i _ => hf i
  · exact sum_nonneg fun i _ => hw i

theorem walk_difference (hw : ∀ k, 0 ≤ w k) (hw' : ∀ k, 0 ≤ w' k)
    (hf : ∀ k, 0 ≤ f k) (hm : ∑ k, w k ≤ W) (hm' : ∑ k, w' k ≤ W)
    (hd : ∀ k, |w k - w' k| ≤ D) (hD : 0 ≤ D) (hW : 1 ≤ W)
    (m : ℕ) (x : Grid N) :
    |walk w f m x - walk w' f m x| ≤ m * W^m * D * ∑ k, f k := by
  have hF : 0 ≤ ∑ k, f k := sum_nonneg fun k _ => hf k
  have hW' : 0 ≤ W := zero_le_one.trans hW
  induction m generalizing x with
  | zero => simp [walk]
  | succ m ih =>
    rw [walk,walk,← sum_sub_distrib]
    have he (k) : w k * walk w f m (x+k) - w' k * walk w' f m (x+k) =
        (w k-w' k)*walk w f m (x+k)+w' k*(walk w f m (x+k)-walk w' f m (x+k)) := by ring
    simp_rw [he]
    rw [sum_add_distrib]
    apply (abs_add_le _ _).trans
    refine (add_le_add (walk_single hw hf hm (a := fun k => w k-w' k) hd hD m x)
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (g := fun k => w' k * (m*W^m*D*∑ i, f i)) fun k _ => ?_))).trans ?_
    · rw [abs_mul,abs_of_nonneg (hw' k)]
      exact mul_le_mul_of_nonneg_left (ih _) (hw' k)
    rw [← sum_mul,pow_succ]
    push_cast
    apply (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity : 0 ≤ W^m) hW) hF) hD)
      (mul_le_mul_of_nonneg_right hm' (by positivity))).trans_eq
    ring

end Kawasaki.Chaos
