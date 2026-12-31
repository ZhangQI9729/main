import Kawasaki.EnergyBandInput

/-! Equivalence of the integral path residual and the retained Fourier equations. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}
variable {hn : 0 < n} {hν : 0 < ν} {hc : 0 < χ}

theorem residual_mode (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n) (D M ν A χ : ℝ)
    (hb : ∀ t, InBand n (X t)) (hi : i ∈ cut n) (s : Window T) :
    amplitudes (residual ht (drift_smooth H hn D M ν A χ) X s) i =
      amplitudes (X ⟨0,le_rfl,ht⟩) i + weakNoise ht ν A 0 i s X 0 +
      χ*rate i*(∫ t, sharpCube ρ D M n i (unfoldPath ht X t) ∂timeLaw s) := by
  have he (t) : amplitudes (unfoldPath ht (bandForce H hn D M ν A χ X) t) i =
      linearPart ν A i (unfoldPath ht X t) - χ*rate i*sharpCube ρ D M n i (unfoldPath ht X t) := by
    change amplitudes (bandDrift ρ D M ν A χ n (X _)) i = _
    rw [drift_mode _ _ _ _ _ _ _ hi,(hb _).disk_eq]
    rfl
  have ha := time_int ((linearPart_cont ν A i).comp (unfold_cont ht X)) s
  have hc' := (time_int ((sharpCube_cont H hn D M i).comp (unfold_cont ht X)) s).const_mul
    (χ*rate i)
  simp only [Function.comp_def] at ha hc'
  change amplitudes (X s - timePrimitive ht (bandForce H hn D M ν A χ X) s) i = _
  rw [sub_amp,primitive_modes]
  simp_rw [he]
  rw [integral_sub ha hc',integral_const_mul,weakNoise]
  ring

theorem residual_galerkin (ht : 0 ≤ T) (H : Cutoff ρ) (hn : 0 < n)
    (hw : ∀ i, w i ⟨0,le_rfl,ht⟩ = 0) :
    residual ht (drift_smooth H hn D M ν A χ) X = bandInput n p w ↔
      Galerkin ht ρ D M ν A χ n p w X := by
  constructor
  · intro he
    have hb := residual_band ht H hn he (bandInput_band _ _ _)
    have h0 : X ⟨0,le_rfl,ht⟩ = diskPhase n p := by
      have hv := congrArg (fun U : Trajectory T => U ⟨0,le_rfl,ht⟩) he
      have hz : bandSignal n w ⟨0,le_rfl,ht⟩ = 0 := by
        simp only [bandSignal,ContinuousMap.coe_mk,hw,zero_div]
        exact map_zero (packModes n)
      simpa only [residual,ContinuousMap.sub_apply,timePrimitive_zero,sub_zero,bandInput,
        ContinuousMap.add_apply,ContinuousMap.const_apply,hz,add_zero] using hv
    refine ⟨hb,h0,fun i hi s => ?_⟩
    have hv := residual_mode ht H hn D M ν A χ hb hi s
    rw [he,bandInput_mode hi,h0,disk_amp hi] at hv
    linarith
  intro h
  have hf := primitive_band ht (X := bandForce H hn D M ν A χ X) (n := n)
    (fun u => drift_band _ _ _ _ _ _ _ (X u))
  ext1 t
  apply amplitudes_inj
  funext i
  by_cases hi : i ∈ cut n
  · rw [residual_mode ht H hn D M ν A χ h.band hi,bandInput_mode hi,h.start,disk_amp hi,
      add_assoc,h.equation i hi]
  exact congrArg (√(rate i) * ·) (((h.band t).sub (hf t) i hi).trans
    (bandInput_band n p w t i hi).symm)

end Kawasaki.Energy

