import Kawasaki.GridNegative

/-! Closure of the fixed Sobolev moment estimates under finite sums
and projection onto the nonconstant grid modes. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Refresh (width width_one)

variable {N p j q : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t B D r : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
    {P : Measure (State N)} [IsProbabilityMeasure P]
    {w : State N} {ρ : Plane → ℝ}
open Refresh (hat hat_zero hat_add hat_scale hat_inv hat_sq hat_apply)
open scoped ComplexConjugate

theorem sob_hat (s : ℝ) (f : Grid N → ℝ) :
    gridHSq s (cx f) = ∑ i ∈ freqBox N, (1+omega i)^s * ‖hat f i‖^2 := rfl

theorem sob_add (s : ℝ) (f g : Grid N → ℝ) :
    gridHSq s (cx (f+g)) ≤ 2 * (gridHSq s (cx f) + gridHSq s (cx g)) := by
  rw [sob_hat,sob_hat,sob_hat,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [show hat (f+g) i = _ from hat_add f g i,← mul_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (omega_weight_pos _).le _)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (hat f i) (hat g i)) 2,
    sq_nonneg (‖hat f i‖ - ‖hat g i‖)]

theorem sob_scale (s t : ℝ) (f : Grid N → ℝ) :
    gridHSq s (cx (fun x => t*f x)) = t^2 * gridHSq s (cx f) := by
  rw [sob_hat,sob_hat,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hat_scale,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_left_comm]

theorem sob_center (s : ℝ) (hf : ∑ i, f i = 0) (ht : ∃ t : ℝ, ∀ i, f i = t+g i) :
    gridHSq s (cx f) ≤ gridHSq s (cx g) := by
  obtain ⟨t,ht⟩ := ht
  rw [sob_hat,sob_hat]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (omega_weight_pos _).le _)
  by_cases he : i = 0
  · rw [he,hat_zero hf,norm_zero]; norm_num
  have hn : (0 : Grid N) ≠ index N i := fun e => he (by
    rw [← centered_index (mem_freqBox.mp hi),← e,centered_zero])
  have hz : hat (fun _ : Grid N => t) i = 0 := by
    have hm : hat (fun _ : Grid N => 1) i = 0 := by
      rw [hat,show (fun _ : Grid N => ((1:ℝ):ℂ)) = mode 0 by ext x; simp,dft_mode,if_neg hn]
    simpa only [mul_one,hm,mul_zero] using hat_scale t (fun _ : Grid N => 1) i
  rw [funext ht,hat_add,hz,zero_add]

namespace Ensemble

def SobOrder (S : Ensemble) (s : ℝ) (p : ℕ)
    (F : ∀ n, State (S.size n) → Grid (S.size n) → ℝ) :=
  S.AtOrder p (fun n w => gridHSq s (cx (F n w)))

namespace SobOrder
variable {S : Ensemble} {F G : ∀ n, State (S.size n) → Grid (S.size n) → ℝ}

theorem add (h : S.SobOrder s p F) (k : S.SobOrder s p G) :
    S.SobOrder s p (fun n w => F n w + G n w) := by
  apply ((AtOrder.add h k).scale 2).mono
  refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
  rw [abs_of_nonneg (gridHSq_nonneg _ _)]
  exact (sob_add _ _ _).trans (le_abs_self _)

theorem scale (h : S.SobOrder s p F) (t : ℝ) :
    S.SobOrder s p (fun n w i => t*F n w i) := by
  unfold SobOrder
  simp_rw [sob_scale]
  exact AtOrder.scale h _

theorem sub (h : S.SobOrder s p F) (k : S.SobOrder s p G) :
    S.SobOrder s p (fun n w => F n w - G n w) := by
  simpa only [neg_one_mul,sub_eq_add_neg,Pi.neg_def] using h.add (k.scale (-1))

theorem center (h : S.SobOrder s p G)
    (he : ∀ᶠ n in atTop, ∀ᵐ w ∂S.P n,
      (∑ i, F n w i) = 0 ∧ ∃ t : ℝ, ∀ i, F n w i = t + G n w i) :
    S.SobOrder s p F := by
  apply AtOrder.mono h
  filter_upwards [he] with n hn
  filter_upwards [hn] with w hw
  simp only [abs_of_nonneg (gridHSq_nonneg _ _)]
  exact sob_center _ hw.1 hw.2

end SobOrder
end Ensemble
end Kawasaki.Auxiliary
