import Kawasaki.EnergyTwinLow

/-! Passage to the two-solution inequality on all time intervals without differentiating a rough trajectory. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
open Auxiliary (cx)
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n R : ℕ} {u v : Spectrum}
  {x y z f g : Rough H} {p q r : Phase} {i : RealMode} {M ν A χ T C D B K L t s : ℝ}
variable {X Y Z : Trajectory T} {φ : ℕ → ℕ} {b c : ℝ → Phase}
variable {ht : 0 ≤ T}
variable {w : Noise T} {P Q : ℝ → Rough H} {B' : ℝ} {ψ : ℕ → ℕ}
variable {U : ℝ} {W : Fin 3 → Paths H T} {j : Fin 3}

def DifferenceBound (ht : 0 ≤ T) (ν K : ℝ) (X Y : Trajectory T) :=
  SubRate T (fun t => ‖unfoldPath ht (X-Y) t‖^2 + ν*gradTime ht (X-Y) t)
    (twinGrowth ht K X Y)

theorem EnhancedEquation.difference_bound (hx : EnhancedEquation ht M ν A χ p Z W X)
    (hy : EnhancedEquation ht M ν A χ q Z W Y) (hd : Dual ρ C) (hn : 0 < ν)
    (hc : 0 < χ) (hw : WickTriple D φ Z W) (hφ : Tendsto φ atTop atTop)
    (hU : ‖W‖ ≤ U) :
    DifferenceBound ht ν (differenceFactor C ν A χ (cap M U)) X Y := by
  obtain ⟨a,ha,ha',hb,he⟩ := hw.diagonal hφ hU M
    (R := fun m n => accum (twinGap ht D M χ W m n X Y Z) T)
    (fun m n => accum_nonneg (twinGap_nn ht D M hc.le W m n X Y Z) T)
    (fun m => hx.twinGap_limit hy hw hc hφ m)
  have h := tendsto_add_atTop_nat 1
  have hl := hx.twinCost_limit hy hn hc h ha' he
  have hh := hx.energy.sub hy.energy H hc.le
  exact sub_rate_limit (fun j => hx.twin_change hy (j+1))
    (fun _ hs => (hh.lowMass_limit H ν hs.2).comp h)
    (hx.energy.growth_int hy.energy _) (fun j => hx.twinCost_int hy D (j+1) (a j))
    (fun j => twinCost_nn ht hn hc.le D M W (Nat.succ_pos j) (ha j) X Y Z) hl
    (fun j => hx.twin_le hy hd hn hc.le (Nat.succ_pos j) (ha j) (hb j))

theorem DifferenceBound.ae (h : DifferenceBound ht ν K X Y)
    (hx : FiniteEnergy ht ρ χ X) (hy : FiniteEnergy ht ρ χ Y)
    (H : Cutoff ρ) (hc : 0 ≤ χ) :
    ∀ᵐ t ∂timeLaw T, DifferentiableAt ℝ (fun s => ‖unfoldPath ht (X-Y) s‖^2) t ∧
      deriv (fun s => ‖unfoldPath ht (X-Y) s‖^2) t + ν*gradFull (unfoldPath ht (X-Y) t) ≤
      twinGrowth ht K X Y t := by
  have ha := (hx.sub hy H hc).2.1
  exact SubRate.derivative h ht (hx.growth_int hy K) ((Changes.primitive ha).scale ν)

end Kawasaki.Energy

