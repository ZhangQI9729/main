import Kawasaki.EnergyBandOperator

/-! The projected bilaplacian and the Fourier coefficients of a phase integral. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}

def linearBand (ν : ℝ) (n : ℕ) : Phase →L[ℝ] Phase :=
  (packModes n).comp (ContinuousLinearMap.pi
    (fun j : ↥(cut n) => (-ν*rate j.val^2) • readCoord j.val))

theorem linearBand_mode (ν : ℝ) (hi : i ∈ cut n) (p : Phase) :
    amplitudes (linearBand ν n p) i = -ν*rate i^2*amplitudes p i := by
  change √(rate i)*synthesize n (fun j => (-ν*rate j.val^2) * p j.val) i = _
  rw [synthesize_keep _ hi,amplitudes]
  ring

theorem linearBand_band (ν : ℝ) (n : ℕ) (p : Phase) :
    InBand n (linearBand ν n p) := synthesize_band _

theorem primitive_modes (ht : 0 ≤ T) (X : Trajectory T) (s : Window T) (i : RealMode) :
    amplitudes (timePrimitive ht X s) i = ∫ t, amplitudes (unfoldPath ht X t) i ∂timeLaw s := by
  have hi : Integrable (unfoldPath ht X) (timeLaw s) :=
    (unfold_cont ht X).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [timePrimitive_apply]
  exact ((√(rate i) • readCoord i).integral_comp_comm hi).symm

theorem primitive_band (ht : 0 ≤ T) (hX : ∀ t, InBand n (X t)) (s : Window T) :
    InBand n (timePrimitive ht X s) := by
  intro i hi
  apply (mul_eq_zero.mp (show amplitudes (timePrimitive ht X s) i = 0 from ?_)).resolve_left
    (sqrt_pos.mpr (rate_pos i)).ne'
  rw [primitive_modes]
  simp only [amplitudes,unfoldPath,hX _ i hi,mul_zero,integral_zero]

def heatAction (ν : ℝ) (n : ℕ) (T : ℝ) : Trajectory T →L[ℝ] Trajectory T :=
  applyAlong (ContinuousMap.const _ (linearBand ν n))

theorem linear_response (ht : 0 ≤ T) (ν : ℝ) (n : ℕ) (V : Trajectory T) :
    ∃ Z, Z - timePrimitive ht (heatAction ν n T Z) = V :=
  (primitive_bijective ht (heatAction ν n T) (norm_nonneg (linearBand ν n))
    (fun X t => (linearBand ν n).le_opNorm (X t))).2 V

end Kawasaki.Energy

