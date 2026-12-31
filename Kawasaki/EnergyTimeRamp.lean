import Kawasaki.EnergyVolterraDerivative

/-! The product rule for the time multiple of a path solving a linearized equation. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}

def timeRamp (X : Trajectory T) : Trajectory T :=
  ⟨fun t => (t:ℝ) • X t,continuous_subtype_val.smul X.continuous⟩

theorem timeRamp_integral (ht : 0 ≤ T)
    (he : X = ContinuousMap.const _ p + timePrimitive ht Y) :
    timeRamp X = timePrimitive ht X + timePrimitive ht (timeRamp Y) := by
  let U (s : ℝ) := p + ∫ r in (0:ℝ)..s, unfoldPath ht Y r
  have hc := unfold_cont ht Y
  have hu (s : ℝ) : HasDerivAt U (unfoldPath ht Y s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (0:ℝ) s)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add p
  have hu' : Continuous U := continuous_iff_continuousAt.mpr fun s => (hu s).continuousAt
  have hx (s : Window T) : X s = U s := congrArg (fun v : Trajectory T => v s) he
  ext1 t
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t.val)
    (f := fun s => s • U s) (f' := fun s => U s + s • unfoldPath ht Y s)
    (fun s _ => by simpa [add_comm] using (hasDerivAt_id' s).smul (hu s))
    ((hu'.add (continuous_id.smul hc)).intervalIntegrable _ _)
  simp only [zero_smul,sub_zero,← hx t] at hh
  change t.val • X t =
    (∫ s in (0:ℝ)..t.val, unfoldPath ht X s) + ∫ s in (0:ℝ)..t.val, unfoldPath ht (timeRamp Y) s
  rw [← hh,← intervalIntegral.integral_add ((unfold_cont ht X).intervalIntegrable _ _)
    ((unfold_cont ht (timeRamp Y)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le t.property.1] at hs
  let v : Window T := ⟨s,hs.1,hs.2.trans t.property.2⟩
  change U v + v.val • unfoldPath ht Y v = unfoldPath ht X v + unfoldPath ht (timeRamp Y) v
  rw [unfold_eq,unfold_eq,unfold_eq,← hx]
  rfl

end Kawasaki.Energy

