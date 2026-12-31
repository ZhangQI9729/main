import Kawasaki.EnergyBarrier

/-! The strict pre-exit condition is open in the path and observation time. -/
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


theorem isOpen_beforeExit (H : Cutoff ρ) (T r₀ : ℝ) :
    IsOpen {p : (Fin 3 → Paths H T) × Window T | beforeExit r₀ p.1 p.2} := by
  let A := {p : ((Fin 3 → Paths H T) × Window T) × Window T |
    p.2 ≤ p.1.2 ∧ 3*r₀ ≤ wickGauge p.1.1 p.2}
  have hg : Continuous (fun p : ((Fin 3 → Paths H T) × Window T) × Window T =>
      wickGauge p.1.1 p.2) := by
    have h := (wickGauge_cont H T).comp
      (show Continuous (fun p : ((Fin 3 → Paths H T) × Window T) × Window T =>
        (p.1.1,p.2)) by fun_prop)
    exact h
  have hc : IsClosed A := (isClosed_le continuous_snd continuous_fst.snd).inter
    (isClosed_le continuous_const hg)
  have he : {p : (Fin 3 → Paths H T) × Window T | beforeExit r₀ p.1 p.2} =
      (Prod.fst '' A)ᶜ := by
    ext p
    constructor
    · rintro hp ⟨⟨q,u⟩,⟨hu,he⟩,rfl⟩
      exact (hp u hu).not_ge he
    intro hp u hu
    exact lt_of_not_ge fun he => hp ⟨(p,u),⟨hu,he⟩,rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hc).isOpen_compl

def enhancedHeat (ht : 0 ≤ T) (H : Cutoff ρ) (D ν : ℝ) (n : ℕ)
    (z : Phase) (w : Noise T) := sharpPowers H D n (projectedHeat ht ν n z w)

theorem enhancedHeat_cont (ht : 0 ≤ T) (H : Cutoff ρ) (D ν : ℝ) (n : ℕ) (z : Phase) :
    Continuous (enhancedHeat ht H D ν n z) :=
  (sharpPowers_continuous H D n).comp (projectedHeat_cont ht ν n z)

theorem exit_event (ht : 0 ≤ T) (H : Cutoff ρ) (D ν r₀ : ℝ) (n : ℕ) (z : Phase) :
    MeasurableSet {p : Noise T × ℝ |
      beforeExit r₀ (enhancedHeat ht H D ν n z p.1) (DPath.point ht p.2)} := by
  have hc : Continuous (fun p : Noise T × ℝ =>
      (enhancedHeat ht H D ν n z p.1,DPath.point ht p.2)) :=
    ((enhancedHeat_cont ht H D ν n z).comp continuous_fst).prodMk
      ((DPath.point_cont ht).comp continuous_snd)
  exact hc.measurable (isOpen_beforeExit H T r₀).measurableSet

end Kawasaki.Energy

