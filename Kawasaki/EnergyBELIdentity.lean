import Kawasaki.EnergyNoiseExpectation

/-! The localized Bismut–Elworthy–Li identity with an adapted stopped control. -/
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

theorem SmoothTest.bel_identity [IsProbabilityMeasure Q] (g : SmoothTest f B)
    (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν) (hc : 0 < χ)
    (D M A : ℝ) (hr : 0 < r₀) (z : Phase) (l : Window T) (p q : Phase)
    (hQ : Wiener T σ Q) (hσ : 0 < σ) (hK : 0 ≤ K)
    (hb : PredictableControl Q K (stoppedControl ht H hn D M ν A χ r₀ z p q))
    (hi : ItoIntegral ht Q σ K (stoppedControl ht H hn D M ν A χ r₀ z p q) ξ) :
    let δ := deltaZeta (Ioi 0) ht H D ν r₀ n z (stoppedControl ht H hn D M ν A χ r₀ z p q)
    let Y := initialSlope ht H hn D M ν A χ r₀ z l f p q
    l.val * (∫ w, Y w ∂Q) =
      ∫ w, f (diskRun ht ρ D M ν A χ n p w l) * (zeta ht H D ν r₀ n z w * ξ w - δ w) ∂Q := by
  intro δ Y
  let X (w) := f (diskRun ht ρ D M ν A χ n p w l)
  let F := localizedTest ht H D M ν A χ r₀ n z l f p
  have hd : Integrable δ Q := (hi.zeta_derivative hb hQ hσ hK H D ν hr n z).1
  have hy : Integrable Y Q := (g.initial_expectation ht H hn hν hc D M A r₀ z l p q hQ).1
  have hx : Integrable (fun w => δ w * X w) Q :=
    hd.mul_bdd (g.meas ht H hn hν hc D M A l p).aestronglyMeasurable
      (ae_of_all _ fun _ => g.bound _)
  have hf : Integrable (fun w => ξ w * F w) Q :=
    (hi.lp.integrable (by norm_num)).mul_bdd
      (g.localized_meas ht H hn hν hc D M A r₀ z l p).aestronglyMeasurable
      (ae_of_all _ (g.localized_bound ht H D M ν A χ r₀ n z l p))
  have he : (∫ w, δ w * X w + l.val * Y w ∂Q) = ∫ w, ξ w * F w ∂Q :=
    g.noise_expectation ht H hn hν hc D M A hr z l p q hQ hσ hK hb hi
  rw [integral_add hx (hy.const_mul _),integral_const_mul] at he
  refine (eq_sub_of_add_eq' he).trans ?_
  rw [← integral_sub hf hx]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp [F,localizedTest,X]
  ring

end Kawasaki.Energy

