import Kawasaki.GramTensor

/-! Explicit sums over tuples of frequencies in the finite group, including addition across the edge of the grid. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {B D r a : ℝ} {u v : Grid N → ℝ}
open scoped ComplexConjugate
variable {q J : ℝ} {ρ : Plane → ℝ} {ψ φ : Frequency → ℝ} {x y : Grid N}
    {U V : Grid N → Grid N → ℝ}

theorem walk_expansion (w f : Grid N → ℝ) (j : ℕ) (t : Grid N) :
    walk w f j t =
      ∑ k : Fin j → Grid N, f (t+∑ i, k i) * ∏ i, w (k i) := by
  induction j generalizing t with
  | zero => simp [walk]
  | succ j ih =>
    rw [walk,← (Fin.consEquiv (n := j) (fun _ => Grid N)).sum_comp]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro z _
    rw [ih,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [Fin.sum_univ_succ,Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,← add_assoc]
    ring

theorem walk_pair_expansion (w ψ φ : Frequency → ℝ) (f : Grid N → ℝ) (j : ℕ) :
    walk (Chaos.spectrum N w ψ φ) (Chaos.intensity f) j 0 =
    ∑ k : Fin j → Grid N, Chaos.intensity f (∑ i, k i) *
      ((∏ i, ψ (centered (k i))) * (∏ i, φ (centered (k i))) * (∏ i, w (centered (k i)))) := by
  rw [walk_expansion]
  simp only [Chaos.spectrum,prod_mul_distrib,zero_add]

theorem walk_two_difference (w ψ φ : Frequency → ℝ) (f : Grid N → ℝ) (j : ℕ) :
    let P a b := walk (Chaos.spectrum N w a b) (Chaos.intensity f) j 0
    P ψ ψ - P ψ φ + (P φ φ - P φ ψ) =
      ∑ k : Fin j → Grid N, Chaos.intensity f (∑ i, k i) *
        ((∏ i, ψ (centered (k i))) - (∏ i, φ (centered (k i))))^2 *
          ∏ i, w (centered (k i)) := by
  intro P
  simp only [P,walk_pair_expansion,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem intensity_folded (f : Grid N → ℝ) (k : Grid N) :
    Chaos.intensity f k = (Fintype.card (Grid N) : ℝ)^2 * ‖hat f (centered k)‖^2 := by
  simpa only [centered_cast] using intensity_hat f (centered k)

end Kawasaki.Auxiliary

