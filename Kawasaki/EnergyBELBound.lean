import Kawasaki.EnergyItoFirstMoment

/-! Bound the localized Bismut–Elworthy–Li expression using only the test supremum and the control budget. -/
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

theorem ItoIntegral.bel_bound [IsProbabilityMeasure Q] (g : ItoIntegral ht Q σ K β ξ)
    (hb : PredictableControl Q K β) (hQ : Wiener T σ Q) (hσ : 0 < σ) (hK : 0 ≤ K)
    (H : Cutoff ρ) (D ν : ℝ) (hr : 0 < r₀) (n : ℕ) (z : Phase)
    {X : Noise T → ℝ} (hx : ∀ w, |X w| ≤ B)
    (hd : ∀ᵐ w ∂Q, |deltaZeta (Ioi 0) ht H D ν r₀ n z β w| ≤ zetaCost H hr ν T * K) :
    let δ := deltaZeta (Ioi 0) ht H D ν r₀ n z β
    |∫ w, X w * (zeta ht H D ν r₀ n z w * ξ w - δ w) ∂Q| ≤
      (√(T/σ) + zetaCost H hr ν T) * K * B := by
  intro δ
  let L := zetaCost H hr ν T * K
  have hB : 0 ≤ B := (abs_nonneg _).trans (hx 0)
  have hi := (g.lp.integrable (by norm_num)).abs
  have hj : Integrable (fun w => |ξ w| + L) Q := hi.add (integrable_const L)
  have hh : ∀ᵐ w ∂Q, ‖X w * (zeta ht H D ν r₀ n z w * ξ w - δ w)‖ ≤ (|ξ w| + L) * B := by
    filter_upwards [hd] with w hw
    rw [Real.norm_eq_abs,abs_mul,mul_comm]
    refine mul_le_mul ((abs_sub _ _).trans (add_le_add ?_ hw)) (hx _) (abs_nonneg _)
      (add_nonneg (abs_nonneg _) ((abs_nonneg _).trans hw))
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (zeta_bound _ _ _ _ _ _ _ _) (abs_nonneg _)).trans_eq
      (one_mul _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hj.mul_const B) hh).trans ?_
  rw [integral_mul_const,integral_add hi (integrable_const _),integral_const,probReal_univ,
    one_smul,add_mul _ _ K]
  exact mul_le_mul_of_nonneg_right (add_le_add (g.first_moment hb hQ hσ hK) le_rfl) hB

end Kawasaki.Energy

