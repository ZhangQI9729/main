import Kawasaki.EnergyBandResponse

/-! Lift the retained noise to H⁻¹ and add the projected initial condition. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}

def bandSignal (n : ℕ) (w : Noise T) : Trajectory T :=
  ⟨fun t => synthesize n (fun j => w j.val t / √(rate j.val)),
    (synthesize_cont n).comp (continuous_pi fun j => (w j.val).continuous.div_const _)⟩

theorem bandSignal_cont (n : ℕ) (T : ℝ) : Continuous (bandSignal (T := T) n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (synthesize_cont n).comp (continuous_pi fun j =>
    (((continuous_apply j.val).comp continuous_fst).eval continuous_snd).div_const _)

theorem bandSignal_mode (hi : i ∈ cut n) (w : Noise T) (s : Window T) :
    amplitudes (bandSignal n w s) i = w i s := by
  rw [amplitudes,bandSignal,ContinuousMap.coe_mk,synthesize_keep _ hi]
  exact mul_div_cancel₀ _ (sqrt_pos.mpr (rate_pos i)).ne'

theorem bandSignal_add (n : ℕ) (w v : Noise T) :
    bandSignal n (w+v) = bandSignal n w + bandSignal n v := by
  ext1 t
  simp only [bandSignal,ContinuousMap.coe_mk,Pi.add_apply,ContinuousMap.add_apply,add_div]
  exact synthesize_add _ _

theorem bandSignal_band (n : ℕ) (w : Noise T) (s : Window T) :
    InBand n (bandSignal n w s) := synthesize_band _

def bandInput (n : ℕ) (p : Phase) (w : Noise T) :=
  ContinuousMap.const (Window T) (diskPhase n p) + bandSignal n w

theorem bandInput_mode (hi : i ∈ cut n) (p : Phase) (w : Noise T) (s : Window T) :
    amplitudes (bandInput n p w s) i = amplitudes p i + w i s := by
  rw [bandInput,ContinuousMap.add_apply,ContinuousMap.const_apply,amplitudes_add,disk_amp hi,
    bandSignal_mode hi]

theorem bandInput_band (n : ℕ) (p : Phase) (w : Noise T) (s : Window T) :
    InBand n (bandInput n p w s) := (diskPhase_band n p).add (bandSignal_band n w s)

theorem bandInput_perturb (n : ℕ) (p q : Phase) (w : Noise T) (u : ℝ) :
    bandInput n (p+u • q) w = bandInput n p w +
      u • ContinuousMap.const (Window T) (diskPhase n q) := by
  ext1 t
  simp only [bandInput,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.const_apply,
    diskPhase_add,diskPhase_smul]
  abel

end Kawasaki.Energy

