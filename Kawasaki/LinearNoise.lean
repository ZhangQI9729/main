import Kawasaki.StateTest

/-! The predictable linear drift of the fluctuation is precisely
the chosen relaxation, including for a corrected Metropolis rate. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
open Chaos
variable {P : Measure (State N)} [IsProbabilityMeasure P]
    {u v : Grid N → ℝ} {p j : ℕ}

theorem spin_drift (K : Kac (Grid N)) (β Q : ℝ) (hs : |spinMean σ| < 1) (u : Grid N → ℝ) :
    K.auxGenerator β Q (spinLinear u) σ =
      ∑ i, Q*(K.auxTarget β σ i-spin σ i+K.auxError β σ i)*u i := by
  have he := innovation_linear K β Q σ σ u
  simp only [innovation,sub_self,zero_sub,K.auxGenerator_spin β σ hs,neg_mul,sum_neg_distrib] at he
  exact neg_injective he.symm

theorem relax_pair (K : Kac (Grid N)) (Q θ : ℝ) (u y : Grid N → ℝ) :
    evaluate u (relax K Q θ y) = evaluate (relax K Q θ u) y := by
  have hf (v z : Grid N → ℝ) :
      evaluate v (relax K Q θ z) = Q*(θ*∑ x, v x*K.apply z x)-Q*∑ x, v x*z x := by
    simp only [evaluate,relax,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hf,K.apply_symm u]
  simp only [evaluate,relax,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem mean_apply (K : Kac (Grid N)) (σ : Config (Grid N)) (u : Grid N → ℝ) :
    ∑ x, K.apply u x * (spin σ x-spinMean σ) = ∑ x, u x * field K σ x := by
  simp only [field,mul_sub,sum_sub_distrib,← sum_mul,apply_total,Kac.field,K.apply_symm u]
  congr 1
  exact sum_congr rfl fun x _ => mul_comm _ _

theorem drift_cancellation (K : Kac (Grid N)) (β θ Q δ : ℝ) (hs : |spinMean σ| < 1)
    (u y : Grid N → ℝ) :
    -evaluate u (velocity K β θ Q δ σ y) +
      K.auxGenerator β Q (spinLinear (loading K δ u)) σ =
      project K δ (relax K Q θ u) (σ,y) := by
  have he : evaluate u (velocity K β θ Q δ σ y) =
      evaluate (relax K Q θ u) y + ∑ i, force K β θ Q δ σ i * K.apply u i := by
    rw [← relax_pair]
    simp only [velocity,evaluate,Pi.add_apply,mul_add,sum_add_distrib,K.apply_symm u
      (force K β θ Q δ σ)]
  rw [he,spin_drift _ _ _ hs]
  rw [← sub_eq_zero]
  have heq := congrArg (fun x => Q/δ*x) (sub_eq_zero.mpr (mean_apply K σ u).symm)
  dsimp only at heq
  rw [mul_zero] at heq
  apply Eq.trans _ heq
  simp only [project,evaluate,noise,fluct,loading,force,relax,mul_sum,← sum_sub_distrib,
    ← sum_add_distrib,← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

end Kawasaki.Auxiliary
