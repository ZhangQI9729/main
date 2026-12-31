import Kawasaki.EnergyStopRegular

/-! The unmodified stopped control is bounded predictably by a constant uniform in the mode cutoff. -/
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


def stoppedControl (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (D M ν A χ r₀ : ℝ)
    (z p q : Phase) :=
  stoppedSignal ht H D ν r₀ n z (initialDerivative ht H hn D M ν A χ p q)

theorem stoppedControl_bound (ht : 0 ≤ T) (H : Cutoff ρ) (hd : Dual ρ C) (hn : 0 < n)
    (hν : 0 < ν) (hc : 0 < χ) (D M A r₀ : ℝ) (z : Phase) (hp : ‖p‖ ≤ L) (q : Phase)
    (w : Noise T) (t : ℝ) :
    ‖stoppedControl ht H hn D M ν A χ r₀ z p q w t‖ ≤
      localizedCost C ν A χ M T (L+1) (3*r₀) * ‖q‖ := by
  unfold stoppedControl stoppedSignal
  split
  next h =>
    exact finiteDerivative_bound H hd hn hν hc h.1 _ h.2.bound hp q
  rw [norm_zero]
  exact mul_nonneg (localizedCost_pos _ _ _ _ _ _ _ _).le (norm_nonneg _)

theorem stoppedControl_predictable (ht : 0 ≤ T) (H : Cutoff ρ) (hd : Dual ρ C) (hn : 0 < n)
    (hν : 0 < ν) (hc : 0 < χ) (D M A r₀ : ℝ) (z : Phase) (hp : ‖p‖ ≤ L) (q : Phase)
    (hQ : Wiener T σ Q) :
    PredictableControl Q (localizedCost C ν A χ M T (L+1) (3*r₀) * ‖q‖)
      (stoppedControl ht H hn D M ν A χ r₀ z p q) :=
  ⟨stoppedSignal_meas ht H D ν r₀ n z (initialDerivative_meas ht H hn hν hc D M A p q),
    stoppedSignal_past ht H hn hν D r₀ z hQ (initialDerivative_past ht H hn hν hc D M A p q hQ),
    stoppedControl_bound ht H hd hn hν hc D M A r₀ z hp q,stoppedSignal_left _ _ _ _ _ _ _ _⟩

theorem stoppedControl_band (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n)
    (hν : 0 < ν) (hc : 0 < χ) (D M A r₀ : ℝ) (z p q : Phase)
    (w : Noise T) (t : ℝ) : InBand n (stoppedControl ht H hn D M ν A χ r₀ z p q w t) := by
  unfold stoppedControl stoppedSignal
  split
  next h => exact initialDerivative_band ht H hn hν hc D M A p q h.1 _
  exact fun _ _ => rfl

end Kawasaki.Energy

