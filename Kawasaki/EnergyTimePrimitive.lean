import Kawasaki.EnergyOutlay

/-! The integral of a continuous phase-valued path as a bounded real-linear map. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}

def timePrimitive (ht : 0 ≤ T) : Trajectory T →L[ℝ] Trajectory T :=
  LinearMap.mkContinuous
    { toFun := fun X => ⟨fun t => ∫ s in (0:ℝ)..(t:ℝ), unfoldPath ht X s,
        (intervalIntegral.continuous_primitive
          (fun a b => (unfold_cont ht X).intervalIntegrable a b) 0).comp continuous_subtype_val⟩
      map_add' := fun X Y => ContinuousMap.ext fun t => intervalIntegral.integral_add
        ((unfold_cont ht X).intervalIntegrable 0 t) ((unfold_cont ht Y).intervalIntegrable 0 t)
      map_smul' := fun c X => ContinuousMap.ext fun _ => intervalIntegral.integral_smul c _ }
    T (by
      intro X
      apply (ContinuousMap.norm_le _ (mul_nonneg ht (norm_nonneg X))).mpr
      intro t
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t:ℝ))
        (f := unfoldPath ht X) (fun s _ => X.norm_coe_le_norm (DPath.point ht s))
      rw [sub_zero,abs_of_nonneg t.property.1,mul_comm] at h
      exact h.trans (mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)))

theorem timePrimitive_apply (ht : 0 ≤ T) (X : Trajectory T) (t : Window T) :
    timePrimitive ht X t = ∫ s, unfoldPath ht X s ∂timeLaw t :=
  intervalIntegral.integral_of_le t.property.1

theorem timePrimitive_zero (ht : 0 ≤ T) (X : Trajectory T) :
    timePrimitive ht X ⟨0,le_rfl,ht⟩ = 0 :=
  intervalIntegral.integral_same

end Kawasaki.Energy

