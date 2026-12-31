import Kawasaki.EnergySignalBound

/-! The localizing random variable and its one-sided variations under predictable shifts. -/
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

def zeta (ht : 0 ≤ T) (H : Cutoff ρ) (D ν r₀ : ℝ) (n : ℕ) (z : Phase) (w : Noise T) :=
  sharpLocalizer H D r₀ n (projectedHeat ht ν n z w)

def deltaZeta (S : Set ℝ) (ht : 0 ≤ T) (H : Cutoff ρ) (D ν r₀ : ℝ) (n : ℕ) (z : Phase)
    (β : Noise T → ℝ → Phase) (w : Noise T) :=
  sharpDirection S H D r₀ n (projectedHeat ht ν n z w) (signalHeat ht ν n (β w))

theorem zeta_bound (ht : 0 ≤ T) (H : Cutoff ρ) (D ν r₀ : ℝ) (n : ℕ) (z : Phase) (w : Noise T) :
    |zeta ht H D ν r₀ n z w| ≤ 1 := by
  have h : zeta ht H D ν r₀ n z w ∈ Icc (0:ℝ) 1 := localizer_mem _ _
  rw [abs_of_nonneg h.1]
  exact h.2

theorem zeta_cont (ht : 0 ≤ T) (H : Cutoff ρ) (D ν r₀ : ℝ) (n : ℕ) (z : Phase) :
    Continuous (zeta ht H D ν r₀ n z) :=
  (sharpLocalizer_continuous H _ _ _).comp (projectedHeat_cont ht ν n z)

theorem zeta_slope (hS : S = Ioi 0 ∨ S = Iio 0)
    (ht : 0 ≤ T) (H : Cutoff ρ) (D ν r₀ : ℝ) (n : ℕ) (z : Phase) (β : Noise T → ℝ → Phase)
    (w : Noise T) :
    HasDerivWithinAt (fun t : ℝ => zeta ht H D ν r₀ n z (w+t • integratedSignal ht (β w)))
      (deltaZeta S ht H D ν r₀ n z β w) S 0 := by
  simp only [zeta,projectedHeat_shift]
  exact sharpLocalizer_derivative hS H D r₀ n _ _

theorem zeta_lipschitz (ht : 0 ≤ T) (H : Cutoff ρ) (D ν : ℝ) (hr : 0 < r₀) (n : ℕ)
    (z : Phase) (hb : PredictableControl Q K β) (hK : 0 ≤ K) :
    ∃ L : ℝ, ∀ w, ∀ t : ℝ, |t| ≤ 1 →
      |zeta ht H D ν r₀ n z (w+t • integratedSignal ht (β w)) - zeta ht H D ν r₀ n z w| ≤
        |t| * L := by
  obtain ⟨L,h⟩ := signalHeat_bound ht H hK ν n
  refine ⟨localizerCost hr * powerIncrementCost H sharpConstant (2*r₀) L,fun w t hu => ?_⟩
  rw [zeta,projectedHeat_shift]
  exact sharpLocalizer_diff_bound hr (h _ (hb.lp w) (hb.bound w)) hu _ D

end Kawasaki.Energy

