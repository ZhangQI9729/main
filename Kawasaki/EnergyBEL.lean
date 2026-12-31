import Kawasaki.EnergyBELBound

/-! Localized BEL formula. No stochastic-integral, cutoff differentiability or derivative estimates are assumed. -/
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

def belCost (H : Cutoff ρ) (hr : 0 < r₀) (C ν A χ M T L σ : ℝ) :=
  (√(T/σ) + zetaCost H hr ν T) * localizedCost C ν A χ M T (L+1) (3*r₀)

theorem belCost_nn (H : Cutoff ρ) (hr : 0 < r₀) (C A M L σ : ℝ)
    (hν : 0 < ν) (ht : 0 ≤ T) (χ : ℝ) :
    0 ≤ belCost H hr C ν A χ M T L σ :=
  mul_nonneg (add_nonneg (sqrt_nonneg _) (zetaCost_nn H hr hν ht))
    (localizedCost_pos _ _ _ _ _ _ _ _).le

theorem localized_bel [IsProbabilityMeasure Q] (ht : 0 ≤ T) (H : Cutoff ρ) (hd : Dual ρ C)
    (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ) (D M A : ℝ) (hr : 0 < r₀)
    (z : Phase) (l : Window T) (hp : ‖p‖ ≤ L) (q : Phase)
    (hQ : Wiener T σ Q) (hσ : 0 < σ) :
    let β := stoppedControl ht H hn D M ν A χ r₀ z p q
    let K := localizedCost C ν A χ M T (L+1) (3*r₀) * ‖q‖
    let δ := deltaZeta (Ioi 0) ht H D ν r₀ n z β
    ∃ ξ, PredictableControl Q K β ∧ ItoIntegral ht Q σ K β ξ ∧
      (∀ᵐ w ∂Q, HasDerivAt (fun t : ℝ => zeta ht H D ν r₀ n z (w+t • integratedSignal ht (β w)))
        (δ w) 0 ∧ |δ w| ≤ zetaCost H hr ν T * K) ∧
      ∀ {f B}, SmoothTest f B → ∃ d : ℝ,
        HasDerivAt (fun t : ℝ => ∫ w, localizedTest ht H D M ν A χ r₀ n z l f (p+t • q) w ∂Q)
          d 0 ∧
        l.val * d = (∫ w, f (diskRun ht ρ D M ν A χ n p w l) *
          (zeta ht H D ν r₀ n z w * ξ w - δ w) ∂Q) ∧
        |l.val * d| ≤ belCost H hr C ν A χ M T L σ * B * ‖q‖ := by
  intro β K δ
  have hK : 0 ≤ K := mul_nonneg (localizedCost_pos _ _ _ _ _ _ _ _).le (norm_nonneg _)
  have hb := stoppedControl_predictable ht H hd hn hν hc D M A r₀ z hp q hQ
  obtain ⟨ξ,hi⟩ := hb.ito_nonneg ht hQ hσ hK
  have hu : ∀ᵐ w ∂Q, |δ w| ≤ zetaCost H hr ν T * K := by
    filter_upwards [hQ.zero ht] with w hw
    exact deltaZeta_bound hw hr hν hK (initialDerivative_band ht H hn hν hc D M A p q hw)
      (hb.bound w)
  refine ⟨ξ,hb,hi,((hi.zeta_derivative hb hQ hσ hK H D ν hr n z).2.1).and hu,?_⟩
  intro f B g
  have he := g.bel_identity ht H hn hν hc D M A hr z l p q hQ hσ hK hb hi
  refine ⟨_,(g.initial_expectation ht H hn hν hc D M A r₀ z l p q hQ).2,he,?_⟩
  rw [he]
  refine (hi.bel_bound hb hQ hσ hK H D ν hr n z
    (X := fun w => f (diskRun ht ρ D M ν A χ n p w l)) (fun _ => g.bound _) hu).trans_eq ?_
  unfold belCost
  ring

end Kawasaki.Energy

