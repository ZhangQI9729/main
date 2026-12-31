import Kawasaki.EnergySharpContinuous

/-! The retained linear process as a joint function of its starting value and the future Wiener path. -/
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


def projectedHeat (ht : 0 ≤ T) (ν : ℝ) (n : ℕ) (z : Phase) (w : Noise T) :=
  heatSolve ht ν n (bandInput n z w)

theorem projectedHeat_cont (ht : 0 ≤ T) (ν : ℝ) (n : ℕ) (z : Phase) :
    Continuous (projectedHeat ht ν n z) :=
  (heatSolve ht ν n).continuous.comp (continuous_const.add (bandSignal_cont n T))

theorem projectedHeat_band (ht : 0 ≤ T) (ν : ℝ) (n : ℕ) (z : Phase) (w : Noise T) (t : Window T) :
    InBand n (projectedHeat ht ν n z w t) :=
  heatSolve_band ht ν (bandInput_band n z w) t

theorem projectedHeat_eq (ht : 0 ≤ T) (ν : ℝ) (n : ℕ) (z : Phase) (w : Noise T) :
    projectedHeat ht ν n z w =
      bandInput n z w + timePrimitive ht (heatAction ν n T (projectedHeat ht ν n z w)) :=
  heatSolve_eq ht ν n _

theorem projectedHeat_initial (ht : 0 ≤ T) (ν : ℝ) (n : ℕ) (z : Phase)
    (hw : ∀ i, w i ⟨0,le_rfl,ht⟩ = 0) :
    projectedHeat ht ν n z w ⟨0,le_rfl,ht⟩ = diskPhase n z := by
  have hz : bandSignal n w ⟨0,le_rfl,ht⟩ = 0 := by
    simp only [bandSignal,ContinuousMap.coe_mk,hw,zero_div]
    exact map_zero (packModes n)
  rw [projectedHeat_eq,ContinuousMap.add_apply,timePrimitive_zero,add_zero,bandInput,
    ContinuousMap.add_apply,hz,add_zero,ContinuousMap.const_apply]

theorem projectedHeat_weak (ht : 0 ≤ T) (ν : ℝ) (z : Phase) (hw : ∀ i, w i ⟨0,le_rfl,ht⟩ = 0)
    (hi : i ∈ cut n) (s : Window T) :
    weakNoise ht ν 0 0 i s (projectedHeat ht ν n z w) 0 = w i s := by
  let Z := projectedHeat ht ν n z w
  have he (t) : amplitudes (unfoldPath ht (heatAction ν n T Z) t) i =
      linearPart ν 0 i (unfoldPath ht Z t) := by
    change amplitudes (linearBand ν n (unfoldPath ht Z t)) i = _
    rw [linearBand_mode ν hi,linearPart,zero_mul,zero_mul,add_zero]
  have hh : amplitudes (Z s) i = amplitudes z i + w i s +
      (∫ t, linearPart ν 0 i (unfoldPath ht Z t) ∂timeLaw s) := by
    calc
      _ = amplitudes ((bandInput n z w + timePrimitive ht (heatAction ν n T Z)) s) i :=
        congrArg (fun x : Trajectory T => amplitudes (x s) i) (projectedHeat_eq ht ν n z w)
      _ = _ := by
        rw [ContinuousMap.add_apply,amplitudes_add,bandInput_mode hi,primitive_modes]
        simp_rw [he]
  rw [weakNoise,projectedHeat_initial ht ν n z hw,disk_amp hi,hh]
  dsimp [Z]
  ring

theorem projectedHeat_shift (ht : 0 ≤ T) (ν : ℝ) (n : ℕ) (z : Phase) (w v : Noise T) (u : ℝ) :
    projectedHeat ht ν n z (w+u • v) = projectedHeat ht ν n z w +
      u • heatSolve ht ν n (bandSignal n v) := by
  unfold projectedHeat bandInput
  rw [bandSignal_add,bandSignal_smul,← add_assoc,map_add,map_smul]

end Kawasaki.Energy

