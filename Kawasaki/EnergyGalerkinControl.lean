import Kawasaki.EnergyGalerkinDerivative

/-! The identity DₖXₙ(t) = t Jₜ for the integrated tangent direction in the retained noise. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}

theorem bandSignal_smul (n : ℕ) (u : ℝ) (w : Noise T) :
    bandSignal n (u • w) = u • bandSignal n w := by
  ext1 t
  simp only [bandSignal,ContinuousMap.coe_mk,Pi.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,
    mul_div_assoc]
  exact map_smul (packModes n) u (fun j => w j.val t / √(rate j.val))

def controlPath (ht : 0 ≤ T) (X : Trajectory T) : Noise T :=
  fun i => ⟨fun s => amplitudes (timePrimitive ht X s) i,((continuous_apply i).comp
    amplitudes_cont).comp (timePrimitive ht X).continuous⟩

theorem controlPath_zero (ht : 0 ≤ T) (X : Trajectory T) (i : RealMode) :
    controlPath ht X i ⟨0,le_rfl,ht⟩ = 0 := by
  simp [controlPath,timePrimitive_zero,amplitudes]

theorem controlPath_adds (ht : 0 ≤ T) (X : Trajectory T) (w : Noise T) :
    Adds w (w + controlPath ht X) (unfoldPath ht X) := by
  intro i s
  rw [Pi.add_apply,ContinuousMap.add_apply,add_sub_cancel_left]
  exact primitive_modes ht X s i

theorem bandSignal_control (ht : 0 ≤ T) (hX : ∀ t, InBand n (X t)) :
    bandSignal n (controlPath ht X) = timePrimitive ht X := by
  ext1 t
  apply amplitudes_inj
  funext i
  by_cases hi : i ∈ cut n
  · exact bandSignal_mode hi _ _
  rw [amplitudes,amplitudes,bandSignal_band _ _ _ i hi,primitive_band ht hX t i hi]

theorem diskRun_driving (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (hc : 0 < χ) (D M A : ℝ) (p : Phase) (hw : ∀ i, w i ⟨0,le_rfl,ht⟩ = 0)
    {v : Noise T} (hv : ∀ i, v i ⟨0,le_rfl,ht⟩ = 0) :
    HasDerivAt (fun u : ℝ => diskRun ht ρ D M ν A χ n p (w+u • v))
      ((variationMap ht (drift_smooth H hn D M ν A χ)
        (diskRun ht ρ D M ν A χ n p w)).symm (bandSignal n v)) 0 := by
  have he := (residual_galerkin ht H hn hw).mpr (diskRun_solves ht H hn hν hc D M A p hw)
  have hd := response_direction ht (drift_smooth H hn D M ν A χ)
    (diskRun ht ρ D M ν A χ n p w) (bandSignal n v)
  rw [he] at hd
  have hf (u : ℝ) : diskRun ht ρ D M ν A χ n p (w+u • v) =
      response ht (drift_smooth H hn D M ν A χ) (bandInput n p w + u • bandSignal n v) := by
    rw [diskRun_response ht H hn hν hc D M A _ (w := w+u • v)
      (fun i => by simp [hw,hv]),bandInput,bandInput,bandSignal_add,bandSignal_smul,add_assoc]
  simp_rw [hf]
  exact hd

theorem diskRun_control (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (hν : 0 < ν)
    (hc : 0 < χ) (D M A : ℝ) (p q : Phase) (hw : ∀ i, w i ⟨0,le_rfl,ht⟩ = 0) :
    let J := initialDerivative ht H hn D M ν A χ p q w
    HasDerivAt (fun u : ℝ => diskRun ht ρ D M ν A χ n p (w+u • controlPath ht J))
      (timeRamp J) 0 := by
  have hd := diskRun_driving ht H hn hν hc D M A p hw
    (controlPath_zero ht (initialDerivative ht H hn D M ν A χ p q w))
  rw [bandSignal_control ht (initialDerivative_band ht H hn hν hc D M A p q hw),
    initialDerivative,variation_response] at hd
  exact hd

end Kawasaki.Energy

