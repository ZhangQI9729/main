import Kawasaki.EnergyLinearBand

/-! The shifted Galerkin equation yields an unshifted path for any continuous forcing. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}

theorem diskPhase_add (n : ℕ) (p q : Phase) :
    diskPhase n (p+q) = diskPhase n p + diskPhase n q := by
  simp only [← synthesize_analyze,show analyze n (p+q) = analyze n p + analyze n q from rfl,
    synthesize_add]

theorem diskPhase_smul (n : ℕ) (c : ℝ) (p : Phase) :
    diskPhase n (c • p) = c • diskPhase n p := by
  rw [← synthesize_analyze,← synthesize_analyze]
  exact map_smul (packModes n) c (analyze n p)

def bandForce (H : Cutoff ρ) (hn : 0 < n) (D M ν A χ : ℝ) (X : Trajectory T) : Trajectory T :=
  ⟨_,(drift_smooth H hn D M ν A χ).continuous.comp X.continuous⟩

theorem drift_split (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (D M ν A χ : ℝ)
    (hb : ∀ s, InBand n (X s)) (Z : Trajectory T) (hi : i ∈ cut n) (r : ℝ) :
    amplitudes (unfoldPath ht (bandForce H hn D M ν A χ (X+Z) - heatAction ν n T Z) r) i =
      galSpeed ht ρ D M ν A χ n X (diskPath n Z) i r := by
  let u := DPath.point ht r
  change amplitudes (bandDrift ρ D M ν A χ n (X u + Z u) - linearBand ν n (Z u)) i =
    linearPart ν A i (X u) + A*rate i*amplitudes (diskPhase n (Z u)) i -
      χ*rate i*sharpCube ρ D M n i (X u + diskPhase n (Z u))
  rw [sub_amp,drift_mode _ _ _ _ _ _ _ hi,linearBand_mode ν hi,diskPhase_add,(hb _).disk_eq,
    linearPart,linearPart,amplitudes_add,disk_amp hi]
  ring

theorem ProjectedShift.residual_eq
    (h : ProjectedShift ht ρ D M ν A χ n (Z ⟨0,le_rfl,ht⟩) Z X)
    (H : Cutoff ρ) (hn : 0 < n) :
    residual ht (drift_smooth H hn D M ν A χ) (X+Z) =
      Z - timePrimitive ht (heatAction ν n T Z) := by
  let W := bandForce H hn D M ν A χ (X+Z) - heatAction ν n T Z
  have hW (s) : InBand n (W s) :=
    (drift_band _ _ _ _ _ _ n (X s + Z s)).sub (linearBand_band _ n (Z s))
  have he : X = timePrimitive ht W := by
    apply ContinuousMap.ext
    intro t
    apply amplitudes_inj
    funext i
    by_cases hi : i ∈ cut n
    · rw [primitive_modes]
      have hx := (h.equation i hi).eq t t.property
      have hh : X ⟨0,le_rfl,ht⟩ = 0 := h.start.trans (sub_self _)
      rw [unfold_eq,unfold_at ht X (left_mem_Icc.mpr ht),hh,
        show amplitudes 0 i = 0 by simp [amplitudes],zero_add] at hx
      exact hx.trans (integral_congr_ae (ae_of_all _ fun r =>
        (drift_split ht H hn D M ν A χ h.band Z hi r).symm))
    rw [amplitudes,amplitudes,h.band _ _ hi,primitive_band ht hW t _ hi]
  unfold W at he
  rw [map_sub] at he
  change X+Z-timePrimitive ht (bandForce H hn D M ν A χ (X+Z)) = _
  linear_combination (norm := abel) he

end Kawasaki.Energy

