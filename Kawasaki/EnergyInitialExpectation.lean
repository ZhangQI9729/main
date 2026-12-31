import Kawasaki.EnergyTestDerivative

/-! The initial derivative of the localized expectation is the integral of the derivative. -/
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

theorem SmoothTest.initial_expectation [IsProbabilityMeasure Q] (g : SmoothTest f B)
    (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ)
    (D M A r₀ : ℝ) (z : Phase) (l : Window T) (p q : Phase) (hQ : Wiener T σ Q) :
    let Y := initialSlope ht H hn D M ν A χ r₀ z l f p q
    Integrable Y Q ∧ HasDerivAt
      (fun t : ℝ => ∫ w, localizedTest ht H D M ν A χ r₀ n z l f (p+t • q) w ∂Q)
      (∫ w, Y w ∂Q) 0 := by
  let F := fun t : ℝ => localizedTest ht H D M ν A χ r₀ n z l f (p+t • q)
  let Y := initialSlope ht H hn D M ν A χ r₀ z l f p q
  obtain ⟨L,hL⟩ := g.initial_increment ht H hn hν hc D M A r₀ z l p q
  have hi : ∀ t, Integrable (F t) Q :=
    fun t => g.localized_int ht H hn hν hc D M A r₀ z l (p+t • q)
  have hl : ∀ᵐ w ∂Q, ∀ t : ℝ, |t| ≤ 1 → |F t w - F 0 w| ≤ |t| * L := by
    simp only [F,zero_smul,add_zero]
    exact (hQ.zero ht).mono fun w hw t _ => hL w hw t
  have hd : ∀ᵐ w ∂Q, HasDerivAt (fun t => F t w) (Y w) 0 :=
    (hQ.zero ht).mono fun _ hw => g.initial_slope H hn hν hc D M A r₀ z l p q hw
  obtain ⟨h₁,h₂⟩ := dominated_slope (D := Iio 0) (G := Y) (by simp) hi (integrable_const L) hl
    (hd.mono fun _ h => h.hasDerivWithinAt)
  exact ⟨h₁,combine_sides h₂ (dominated_slope (D := Ioi 0) (G := Y) (by simp) hi
    (integrable_const L) hl (hd.mono fun _ h => h.hasDerivWithinAt)).2⟩

end Kawasaki.Energy

