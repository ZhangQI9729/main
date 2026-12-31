import Kawasaki.EnergyExitEvent

/-! The actual pre-exit event is determined by past increments, including the current endpoint. -/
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


theorem gauge_causal (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (D : ℝ) (z : Phase) (hw : ∀ i, w i ⟨0,le_rfl,ht⟩ = 0) (hs : SameBefore l w v) :
    wickGauge (enhancedHeat ht H D ν n z w) l = wickGauge (enhancedHeat ht H D ν n z v) l := by
  refine congrArg norm (funext fun j => ?_)
  change Chaos.power H roughOrder D (j.val+1) true n
      (spectrum 0 (projectedHeat ht ν n z w l)) =
    Chaos.power H roughOrder D (j.val+1) true n (spectrum 0 (projectedHeat ht ν n z v l))
  rw [projectedHeat_causal ht H hn hν z hw hs]

theorem beforeExit_causal (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (D r₀ : ℝ) (z : Phase) (hw : ∀ i, w i ⟨0,le_rfl,ht⟩ = 0) (hs : SameBefore l w v) :
    beforeExit r₀ (enhancedHeat ht H D ν n z w) l ↔
      beforeExit r₀ (enhancedHeat ht H D ν n z v) l := by
  unfold beforeExit
  exact forall_congr' fun s => forall_congr' fun h => by
    rw [gauge_causal ht H hn hν D z hw (hs.earlier h)]

theorem beforeExit_past (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (D r₀ : ℝ) (z : Phase) (hQ : Wiener T σ Q) (l : Window T) :
    Past Q l (fun w => beforeExit r₀ (enhancedHeat ht H D ν n z w) l) := by
  intro u t hu ht' y _
  filter_upwards [hQ.zero ht] with w hw
  exact propext (beforeExit_causal ht H hn hν D r₀ z hw ((same_pulse y ht' w).earlier hu)).symm

def zeroStart (ht : 0 ≤ T) (w : Noise T) := ∀ i, w i ⟨0,le_rfl,ht⟩ = 0

theorem zeroStart_meas (ht : 0 ≤ T) : MeasurableSet {w | zeroStart ht w} := by
  unfold zeroStart
  rw [setOf_forall]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun
    ((continuous_eval_const _).measurable.comp (measurable_pi_apply i)) measurable_const

theorem zeroStart_same (ht : 0 ≤ T) (hs : SameBefore l w v) :
    zeroStart ht w ↔ zeroStart ht v := by
  unfold zeroStart
  exact forall_congr' fun i => by rw [hs i ⟨0,le_rfl,ht⟩ l.property.1]

end Kawasaki.Energy

