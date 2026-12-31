import Kawasaki.Hermite

/-! Finite polarization of a product of real numbers. -/
open Finset
noncomputable section
namespace Kawasaki.Auxiliary
variable {ι : Type}

def alternating (s : Finset ι) (x : ι → ℝ) (n : ℕ) (z : ℝ) :=
  ∑ t ∈ s.powerset, (-1:ℝ)^(s.card-t.card)*(z+∑ i ∈ t, x i)^n

theorem alternating_deriv (s : Finset ι) (x : ι → ℝ) (n : ℕ) (z : ℝ) :
    HasDerivAt (alternating s x (n+1)) ((n+1:ℝ)*alternating s x n z) z := by
  rw [alternating,mul_sum]
  apply HasDerivAt.fun_sum
  intro t _
  convert ((((hasDerivAt_id' z).add_const (∑ i ∈ t, x i)).pow (n+1)).const_mul
    ((-1:ℝ)^(s.card-t.card))) using 1
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
  ring

theorem alternating_insert [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) (n : ℕ) (z : ℝ)
    {a : ι} (ha : a ∉ s) :
    alternating (insert a s) x n z = alternating s x n (z+x a) - alternating s x n z := by
  unfold alternating
  rw [sum_powerset_insert ha,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro t ht
  have ht' := mem_powerset.mp ht
  have hn : a ∉ t := fun h => ha (ht' h)
  rw [card_insert_of_notMem ha,card_insert_of_notMem hn,sum_insert hn,
    show s.card+1-t.card = s.card-t.card+1 by have := card_le_card ht'; omega,
    Nat.add_sub_add_right,pow_succ,← add_assoc]
  ring

theorem alternating_eq (s : Finset ι) (x : ι → ℝ) (z : ℝ) :
    alternating s x s.card z = (s.card.factorial:ℝ)*∏ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty => simp [alternating]
  | @insert a s ha ih =>
    let d := (s.card+1:ℝ)*((s.card.factorial:ℝ)*∏ i ∈ s, x i)
    have hd (r : ℝ) : HasDerivAt (fun t => alternating s x (s.card+1) t-d*t) 0 r := by
      have he := (alternating_deriv s x s.card r).fun_sub ((hasDerivAt_id' r).const_mul d)
      rw [ih,mul_one,show (s.card+1:ℝ)*((s.card.factorial:ℝ)*∏ i ∈ s, x i) = d from rfl,
        sub_self] at he
      exact he
    have he := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) (z+x a) z
    rw [card_insert_of_notMem ha,alternating_insert s x _ z ha,prod_insert ha,Nat.factorial_succ]
    push_cast
    unfold d at he
    linarith

theorem polarization (s : Finset ι) (x : ι → ℝ) :
    (s.card.factorial:ℝ)*(∏ i ∈ s, x i) =
      ∑ t ∈ s.powerset, (-1:ℝ)^(s.card-t.card)*(∑ i ∈ t, x i)^s.card := by
  simpa only [alternating,zero_add] using (alternating_eq s x 0).symm

end Kawasaki.Auxiliary
