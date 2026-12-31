import Kawasaki.EnergyBELSegment

/-! The enhanced heat used by the localizer is exactly the sharp cutoff of the actual reference path. -/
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


theorem LinearReference.projected (hz : LinearReference ht H M ν w Z) (hn : 0 < n) (hν : 0 < ν) :
    projectedHeat ht ν n (Z ⟨0,le_rfl,ht⟩) w = diskPath n Z := by
  have h : Galerkin ht ρ 0 0 ν 0 0 n (Z ⟨0,le_rfl,ht⟩) w (diskPath n Z) := by
    refine ⟨fun _ => diskPhase_band _ _,rfl,fun _ hi s => ?_⟩
    rw [hz.disk_weak hi,zero_mul,zero_mul,add_zero]
  ext1 l
  exact (projectedHeat_galerkin ht ν n _ hz.zero).prefix_unique h H hn hν le_rfl
    (fun _ _ _ => rfl)

theorem sharpPowers_disk (H : Cutoff ρ) (hn : 0 < n) (D : ℝ) (Z : Trajectory T) :
    sharpPowers H D n (diskPath n Z) = sharpPowers H D n Z := by
  have he : diskPath n (diskPath n Z) = diskPath n Z :=
    ContinuousMap.ext fun _ => (diskPhase_band n _).disk_eq
  funext j
  ext1 s
  apply coeff_injective H roughOrder
  change data _ = data _
  rw [sharpPowers_data H hn,sharpPowers_data H hn,he]

theorem LinearReference.enhanced (hz : LinearReference ht H M ν w Z) (hn : 0 < n)
    (hν : 0 < ν) (D : ℝ) :
    enhancedHeat ht H D ν n (Z ⟨0,le_rfl,ht⟩) w = sharpPowers H D n Z := by
  rw [enhancedHeat,hz.projected hn hν,sharpPowers_disk H hn]

end Kawasaki.Energy

