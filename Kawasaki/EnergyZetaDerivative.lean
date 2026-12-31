import Kawasaki.EnergyZeta

/-! The two one-sided derivatives of the nonsmooth norm cutoff agree along the predictable direction almost surely. -/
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

theorem ItoIntegral.zeta_derivative [IsProbabilityMeasure Q] (g : ItoIntegral ht Q σ K β ξ)
    (hb : PredictableControl Q K β) (hQ : Wiener T σ Q) (hσ : 0 < σ) (hK : 0 ≤ K)
    (H : Cutoff ρ) (D ν : ℝ) (hr : 0 < r₀) (n : ℕ) (z : Phase) :
    let δ := deltaZeta (Ioi 0) ht H D ν r₀ n z β
    Integrable δ Q ∧
      (∀ᵐ w ∂Q, HasDerivAt (fun t : ℝ => zeta ht H D ν r₀ n z (w+t • integratedSignal ht (β w)))
        (δ w) 0) ∧
      (∫ w, δ w ∂Q) = ∫ w, ξ w * zeta ht H D ν r₀ n z w ∂Q := by
  obtain ⟨L,hL⟩ := zeta_lipschitz ht H D ν hr n z hb hK
  exact (g.traces hb hQ hσ hK (zeta_cont ht H D ν r₀ n z).measurable
    (zeta_bound ht H D ν r₀ n z) (ae_of_all _ hL)
    (G₁ := deltaZeta (Ioi 0) ht H D ν r₀ n z β) (G₂ := deltaZeta (Iio 0) ht H D ν r₀ n z β)
    (ae_of_all _ fun _ => sharpDirection_le hr H D n _ _)
    (ae_of_all _ (zeta_slope (Or.inl rfl) ht H D ν r₀ n z β))
    (ae_of_all _ (zeta_slope (Or.inr rfl) ht H D ν r₀ n z β))).2

theorem signalHeat_active (hw : zeroStart ht w)
    (hr : 0 < r₀) (hu : ‖enhancedHeat ht H D ν n z w‖ ≤ 2*r₀)
    (hJ : ∀ l, InBand n (J w l)) :
    signalHeat ht ν n (stoppedSignal ht H D ν r₀ n z J w) = heatControl ht ν n (J w) := by
  rw [signalHeat,stoppedSignal_active hw hr hu,integratedSignal_path,bandSignal_control ht hJ]
  rfl

end Kawasaki.Energy

