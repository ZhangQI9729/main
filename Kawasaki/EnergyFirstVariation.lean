import Kawasaki.EnergyTimeRamp

/-! Initial and Cameron–Martin variations along the same continuous path. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}

def firstVariation (ht : 0 ≤ T) (hF : ContDiff ℝ 1 F) (X : Trajectory T) (p : Phase) :=
  (variationMap ht hF X).symm (ContinuousMap.const _ p)

theorem variational_equation (ht : 0 ≤ T) (hF : ContDiff ℝ 1 F) (X : Trajectory T)
    (p : Phase) :
    firstVariation ht hF X p = ContinuousMap.const _ p + timePrimitive ht
      (applyAlong (pathJacobian hF X) (firstVariation ht hF X p)) :=
  sub_eq_iff_eq_add.mp ((variationMap ht hF X).apply_symm_apply (ContinuousMap.const _ p))

theorem variation_response (ht : 0 ≤ T) (hF : ContDiff ℝ 1 F) (X : Trajectory T)
    (p : Phase) :
    (variationMap ht hF X).symm (timePrimitive ht (firstVariation ht hF X p)) =
      timeRamp (firstVariation ht hF X p) := by
  let J := firstVariation ht hF X p
  let R := applyAlong (pathJacobian hF X)
  have hu : timeRamp (R J) = R (timeRamp J) :=
    ContinuousMap.ext fun t => (map_smul (pathJacobian hF X t) t.val (J t)).symm
  have he : timeRamp J = timePrimitive ht J + timePrimitive ht (timeRamp (R J)) :=
    timeRamp_integral ht (variational_equation ht hF X p)
  apply (variationMap ht hF X).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [hu] at he
  exact eq_sub_iff_add_eq.mpr he.symm

theorem response_direction (ht : 0 ≤ T) (hF : ContDiff ℝ 1 F) (X V : Trajectory T) :
    HasDerivAt (fun u : ℝ => response ht hF (residual ht hF X + u • V))
      ((variationMap ht hF X).symm V) 0 := by
  have hh : HasDerivAt (fun u : ℝ => residual ht hF X + u • V) V 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const V).const_add (residual ht hF X)
  have hv : HasFDerivAt (response ht hF) (variationMap ht hF X).symm.toContinuousLinearMap
      (residual ht hF X + (0:ℝ) • V) := by
    rw [zero_smul,add_zero]
    exact (response_derivative ht hF X).hasFDerivAt
  exact hv.comp_hasDerivAt 0 hh

theorem response_control (ht : 0 ≤ T) (hF : ContDiff ℝ 1 F) (X : Trajectory T) (p : Phase) :
    let J := firstVariation ht hF X p
    HasDerivAt (fun u : ℝ => response ht hF (residual ht hF X + u • timePrimitive ht J))
      (timeRamp J) 0 := by
  simpa only [variation_response] using
    response_direction ht hF X (timePrimitive ht (firstVariation ht hF X p))

end Kawasaki.Energy

