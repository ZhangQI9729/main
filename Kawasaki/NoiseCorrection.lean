import Kawasaki.RowResponse

/-! Exact bracket for a linear observable and its pointwise
exponential Taylor bound. -/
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

theorem bracket_expansion (K : Kac (Grid N)) (β Q : ℝ) (σ : Config (Grid N)) (v : Grid N → ℝ) :
    K.auxBracket β Q σ v = Q * ∑ i, ∑ j, K.auxRate β σ i j *
      (spinLinear v (exch i j σ) - spinLinear v σ)^2 := by
  rw [← K.auxBracket_eq]
  simp only [Kac.auxGenerator,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem correction_exp (K : Kac (Grid N)) (β : ℝ) (hQ : 0 ≤ Q)
    (σ : Config (Grid N)) (hv : ∀ i, |v i| ≤ 1/4) (x : ℝ) :
    correction K β Q v σ x exp (exp x) ≤ K.auxBracket β Q σ v * exp x := by
  rw [correction,bracket_expansion,mul_assoc]
  simp only [sum_mul]
  apply mul_le_mul_of_nonneg_left _ hQ
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (K.auxRate_nonneg _ _ _ _)
  have hx := exp_taylor _ ((spin_jump_bound σ v hv i j).trans (by norm_num))
  rw [exp_add]
  linarith [mul_le_mul_of_nonneg_right hx (exp_pos x).le]

theorem bracket_bound (K : Kac (Grid N)) (hβ : |β| ≤ 2) (hσ : |spinMean σ| ≤ 1/2)
    (hd : 0 < δ) (hQ : Q = Fintype.card (Grid N)*δ^2) (u : Grid N → ℝ) :
    K.auxBracket β Q σ (loading K δ u) ≤ mgfCost*energy (K.apply u) := by
  have hq : 0 ≤ Q := by rw [hQ]; positivity
  rw [← energy_loading K hd hQ,← mul_assoc]
  exact (K.auxBracket_le σ _ β _ hq hβ hσ).trans
    (mul_le_mul_of_nonneg_left (center_sq_le _) (mul_nonneg mgfCost_pos.le hq))

theorem correction_cont (K : Kac (Grid N)) (β Q δ : ℝ) (v u : Grid N → ℝ)
    {φ d : ℝ → ℝ} (hφ : Continuous φ) (hd : Continuous d) :
    Continuous (fun w : State N => correction K β Q v w.1 (project K δ u w) φ
      (d (project K δ u w))) := by
  have hm (f : Config (Grid N) → ℝ) : Continuous (fun w : State N => f w.1) :=
    (continuous_of_discreteTopology (f := f)).comp continuous_fst
  have hs (i j : Grid N) := hm (fun σ => spinLinear v (exch i j σ) - spinLinear v σ)
  have hx := project_cont K δ u
  exact continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (hm (fun σ => K.auxRate β σ i j)).mul
      (((hφ.comp (hx.add (hs i j))).sub (hφ.comp hx)).sub ((hd.comp hx).mul (hs i j))))

end Kawasaki.Auxiliary
