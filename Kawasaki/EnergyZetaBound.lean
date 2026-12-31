import Kawasaki.EnergyZetaDerivative

/-! The bound for the cutoff derivative independent of the Galerkin dimension and the auxiliary starting point. -/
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

def zetaCost (H : Cutoff ρ) (hr : 0 < r₀) (ν T : ℝ) :=
  sharpDirectionCost H hr * (halfCost * smoothingCost ν T)

theorem zetaCost_nn (H : Cutoff ρ) (hr : 0 < r₀) (hν : 0 < ν) (ht : 0 ≤ T) :
    0 ≤ zetaCost H hr ν T :=
  mul_nonneg (sharpDirectionCost_nn _ _) (mul_nonneg halfCost_nn (by unfold smoothingCost; positivity))

theorem deltaZeta_bound (hw : zeroStart ht w) (hr : 0 < r₀) (hν : 0 < ν)
    (hK : 0 ≤ K) (hJ : ∀ l, InBand n (J w l))
    (hb : ∀ t, ‖stoppedSignal ht H D ν r₀ n z J w t‖ ≤ K) :
    |deltaZeta (Ioi 0) ht H D ν r₀ n z (stoppedSignal ht H D ν r₀ n z J) w| ≤
      zetaCost H hr ν T * K := by
  by_cases hu : ‖enhancedHeat ht H D ν n z w‖ ≤ 2*r₀
  · have hj : ‖J w‖ ≤ K := by
      refine (ContinuousMap.norm_le _ hK).mpr (fun t => ?_)
      specialize hb t
      rwa [stoppedSignal_active hw hr hu,unfold_eq] at hb
    unfold deltaZeta
    rw [signalHeat_active hw hr hu hJ,zetaCost,mul_assoc]
    refine (sharpDirection_bound hr (Or.inl rfl) H D n _ _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sharpDirectionCost_nn _ _)
    exact (heatControl_half ht H hν hJ).trans (mul_le_mul_of_nonneg_left hj
      (mul_nonneg halfCost_nn (by unfold smoothingCost; positivity)))
  unfold enhancedHeat at hu
  rw [deltaZeta,sharpDirection,localDirection_zero hr (not_le.mp hu),abs_zero]
  exact mul_nonneg (zetaCost_nn _ _ hν ht) hK

end Kawasaki.Energy

