import Kawasaki.EnergyFirstVariation
import Kawasaki.EnergyGalerkinBorel

/-! Band evaluation, synthesis and the unshifted Galerkin vector field in the H⁻¹ coordinates. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}

def readCoord (i : RealMode) : Phase →L[ℝ] ℝ where
  toFun p := p i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := phase_eval i

def packModes (n : ℕ) : Modes n →L[ℝ] Phase where
  toFun := synthesize n
  map_add' := synthesize_add
  map_smul' c x := by
    apply lp.ext
    funext i
    by_cases hi : i ∈ cut n
    · change synthesize n (c • x) i = c • synthesize n x i
      rw [synthesize_keep _ hi,synthesize_keep _ hi]; rfl
    change synthesize n (c • x) i = c • synthesize n x i
    rw [synthesize_band _ _ hi,synthesize_band _ _ hi,smul_zero]
  cont := synthesize_cont n

def bandDrift (ρ : Plane → ℝ) (D M ν A χ : ℝ) (n : ℕ) (p : Phase) :=
  synthesize n (bandVector ρ D M ν A χ n (analyze n p,0))

theorem drift_smooth (H : Cutoff ρ) (hn : 0 < n) (D M ν A χ : ℝ) :
    ContDiff ℝ 1 (bandDrift ρ D M ν A χ n) := by
  have hu : ContDiff ℝ 1 (analyze n) :=
    contDiff_pi.mpr fun i => (readCoord i.val).contDiff
  exact (packModes n).contDiff.comp ((bandVector_smooth H hn D M ν A χ).comp
    (hu.prodMk contDiff_const))

theorem drift_mode (ρ : Plane → ℝ) (D M ν A χ : ℝ) (p : Phase) (hi : i ∈ cut n) :
    amplitudes (bandDrift ρ D M ν A χ n p) i = linearPart ν A i (diskPhase n p) -
      χ*rate i*sharpCube ρ D M n i (diskPhase n p) := by
  have hz : synthesize n 0 = 0 := map_zero (packModes n)
  rw [amplitudes,bandDrift,synthesize_keep _ hi,bandVector,add_zero,hz,synthesize_analyze]
  rw [mul_div_cancel₀ _ (sqrt_pos.mpr (rate_pos i)).ne']
  simp [amplitudes]

theorem drift_band (ρ : Plane → ℝ) (D M ν A χ : ℝ) (n : ℕ) (p : Phase) :
    InBand n (bandDrift ρ D M ν A χ n p) := synthesize_band _

end Kawasaki.Energy

