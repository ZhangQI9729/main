import Kawasaki.EnergyBELIdentity

/-! First absolute moment of the stopped stochastic integral from the exact isometry. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}
variable {k : Frequency} {j m : ℕ} {U : Spectrum}
open Wick
variable {γ : ℝ} {u : ℝ} {R : ProductRule (1/2) roughOrder C}
variable {r₀ : ℝ} {S : Set ℝ}
variable {z : Phase} {v : Noise T} {l : Window T}
variable {b : ℝ → Phase}
variable {Q : Measure (Noise T)} {σ : ℝ}
variable {W : Fin 3 → Paths H T} {h : Window T} {J : Noise T → Trajectory T}

variable {β : Noise T → ℝ → Phase} {ξ : Noise T → ℝ} {hr : 0 < r₀}
variable {f : Phase → ℝ} {c : ℝ}

theorem ItoIntegral.first_moment [IsProbabilityMeasure Q] (g : ItoIntegral ht Q σ K β ξ)
    (hb : PredictableControl Q K β) (hQ : Wiener T σ Q) (hσ : 0 < σ) (hK : 0 ≤ K) :
    (∫ w, |ξ w| ∂Q) ≤ √(T/σ) * K := by
  have h : (∫ w, |ξ w| ∂Q) ≤ √(∫ w, ξ w ^ 2 ∂Q) := by
    simpa using real_cauchy g.lp (memLp_const (1:ℝ))
  refine h.trans ?_
  rw [g.isometry hQ hσ hK,← sqrt_sq hK,← sqrt_mul (div_nonneg ht hσ.le)]
  apply sqrt_le_sqrt
  have ha : Integrable (fun w => action T (β w)/σ) Q :=
    Integrable.of_bound ((action_measurable hb.meas).div_const _).aestronglyMeasurable
      (T*K^2/σ) (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (action_nn _ _) hσ.le)]
        exact div_le_div_of_nonneg_right (hb.energy ht w) hσ.le)
  calc
    _ ≤ ∫ _ : Noise T, T*K^2/σ ∂Q := integral_mono ha (integrable_const _)
      (fun w => div_le_div_of_nonneg_right (hb.energy ht w) hσ.le)
    _ = _ := by simp [div_mul_eq_mul_div]

end Kawasaki.Energy

