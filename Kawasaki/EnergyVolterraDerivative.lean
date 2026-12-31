import Kawasaki.EnergyPathDerivative

/-! The solution operator is strictly differentiable at each attainable additive forcing path. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {a d ν A χ M T D C K L B s t : ℝ}
  {ht : 0 ≤ T} {X Y Z V : Trajectory T} {p q r : Phase} {i : RealMode} {n : ℕ}
  {F G : Phase → Phase} {w : Noise T}

def residual (ht : 0 ≤ T) (hF : ContDiff ℝ 1 F) (X : Trajectory T) :=
  X - timePrimitive ht ((⟨F,hF.continuous⟩ : C(Phase,Phase)).comp X)

theorem residual_inj (ht : 0 ≤ T) (hF : ContDiff ℝ 1 F) :
    Function.Injective (residual ht hF) := by
  intro X Y he
  have hs := (isCompact_range X.continuous).union (isCompact_range Y.continuous)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
    hF.locallyLipschitz.locallyLipschitzOn
  apply primitive_injective ht K.coe_nonneg _ he
  intro t
  simpa only [dist_eq_norm] using hK.dist_le_mul (X t) (Or.inl (mem_range_self t))
    (Y t) (Or.inr (mem_range_self t))

def response (ht : 0 ≤ T) (hF : ContDiff ℝ 1 F) := Function.invFun (residual ht hF)

theorem response_eq (ht : 0 ≤ T) (hF : ContDiff ℝ 1 F) (X : Trajectory T) :
    response ht hF (residual ht hF X) = X :=
  Function.leftInverse_invFun (residual_inj ht hF) X

def pathJacobian (hF : ContDiff ℝ 1 F) (X : Trajectory T) : C(Window T,Phase →L[ℝ] Phase) :=
  ⟨fun t => fderiv ℝ F (X t),(hF.continuous_fderiv one_ne_zero).comp X.continuous⟩

def variationMap (ht : 0 ≤ T) (hF : ContDiff ℝ 1 F) (X : Trajectory T) :
    Trajectory T ≃L[ℝ] Trajectory T :=
  let L := pathJacobian hF X
  have hb := primitive_bijective ht (applyAlong L) (norm_nonneg L)
    (fun Y t => ((L t).le_opNorm (Y t)).trans
      (mul_le_mul_of_nonneg_right (L.norm_coe_le_norm t) (norm_nonneg _)))
  ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2)

theorem response_derivative (ht : 0 ≤ T) (hF : ContDiff ℝ 1 F) (X : Trajectory T) :
    HasStrictFDerivAt (response ht hF)
      (variationMap ht hF X).symm.toContinuousLinearMap (residual ht hF X) := by
  have h : HasStrictFDerivAt (residual ht hF) (variationMap ht hF X).toContinuousLinearMap X :=
    (hasStrictFDerivAt_id X).sub
      ((timePrimitive ht).hasStrictFDerivAt.comp X (pointwise_derivative hF X))
  exact h.to_localInverse.congr_of_eventuallyEq
    (EventuallyEq.symm (h.localInverse_unique (Eventually.of_forall (response_eq ht hF))))

end Kawasaki.Energy

