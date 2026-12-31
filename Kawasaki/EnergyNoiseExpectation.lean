import Kawasaki.EnergyInitialExpectation

/-! Integration by parts for the product of the localization and a test of the Galerkin solution. -/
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

theorem SmoothTest.noise_expectation [IsProbabilityMeasure Q] (g : SmoothTest f B)
    (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ)
    (D M A : ℝ) (hr : 0 < r₀) (z : Phase) (l : Window T) (p q : Phase)
    (hQ : Wiener T σ Q) (hσ : 0 < σ) (hK : 0 ≤ K)
    (hb : PredictableControl Q K (stoppedControl ht H hn D M ν A χ r₀ z p q))
    (hi : ItoIntegral ht Q σ K (stoppedControl ht H hn D M ν A χ r₀ z p q) ξ) :
    let δ := deltaZeta (Ioi 0) ht H D ν r₀ n z (stoppedControl ht H hn D M ν A χ r₀ z p q)
    let X := fun w => f (diskRun ht ρ D M ν A χ n p w l)
    let Y := initialSlope ht H hn D M ν A χ r₀ z l f p q
    (∫ w, δ w * X w + l.val * Y w ∂Q) =
      ∫ w, ξ w * localizedTest ht H D M ν A χ r₀ n z l f p w ∂Q := by
  intro δ X Y
  obtain ⟨L,hL⟩ := g.noise_increment ht H hn hν hc D M A hr z l p hb hK
  have hu := (hi.zeta_derivative hb hQ hσ hK H D ν hr n z).2.1
  refine (hi.ibp hb hQ hσ hK (Or.inl rfl) (g.localized_meas ht H hn hν hc D M A r₀ z l p)
    (g.localized_bound ht H D M ν A χ r₀ n z l p) ((hQ.zero ht).mono fun w hw => hL w hw)
    (G := fun w => δ w * X w + l.val * Y w) ?_).2
  filter_upwards [hu,hQ.zero ht] with w hw hv
  exact (g.noise_slope H hn hν hc D M A hr z l p q hv (hb.lp w) hw).hasDerivWithinAt

end Kawasaki.Energy

