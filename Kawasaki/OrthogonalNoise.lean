import Kawasaki.NoiseProduct

/-! Extension by an independent noise on the orthogonal complement
of a closed subspace. The original coordinates are unchanged. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace Kawasaki
variable {W ι : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open ProbabilityTheory Submodule
namespace Isonormal
variable {D : Type} [MeasurableSpace D] {Q : Measure D} [IsProbabilityMeasure Q]
variable {V : Submodule ℝ E} [V.HasOrthogonalProjection]

def joined (ξ : Isonormal P V) (ζ : Isonormal Q E) : E →ₗ[ℝ] Lp ℝ 2 (P.prod Q) :=
  ((leftLift P Q).toLinearMap.comp ξ.action.toLinearMap).comp V.orthogonalProjection.toLinearMap +
  ((rightLift P Q).toLinearMap.comp ζ.action.toLinearMap).comp
    (LinearMap.id - V.starProjection.toLinearMap)

theorem joined_eq (ξ : Isonormal P V) (ζ : Isonormal Q E) (x : E) :
    joined ξ ζ x = leftLift P Q (ξ.action (V.orthogonalProjection x)) +
      rightLift P Q (ζ.action (x - V.starProjection x)) := rfl

theorem joined_norm (ξ : Isonormal P V) (ζ : Isonormal Q E) (x : E) :
    ‖joined ξ ζ x‖ = ‖x‖ := by
  have he : ‖joined ξ ζ x‖^2 = ‖x‖^2 := by
    rw [joined_eq,norm_add_sq (ζ.mean _),LinearIsometry.norm_map,LinearIsometry.norm_map,add_comm]
    simp only [sq]
    exact (V.orthogonalProjectionFn_norm_sq x).symm
  nlinarith [norm_nonneg (joined ξ ζ x),norm_nonneg x]

def extend (ξ : Isonormal P V) (ζ : Isonormal Q E) : Isonormal (P.prod Q) E where
  action := ⟨joined ξ ζ,joined_norm ξ ζ⟩
  normal _ := normal_add (ξ.normal _) (ζ.normal _) (ζ.mean _)

theorem extend_eq (ξ : Isonormal P V) (ζ : Isonormal Q E) (x : V) :
    (ξ.extend ζ).action x.val = leftLift P Q (ξ.action x) := by
  change joined ξ ζ x.val = _
  rw [joined_eq,orthogonalProjection_mem_subspace_eq_self,
    starProjection_mem_subspace_eq_self,sub_self,map_zero,map_zero,add_zero]

end Isonormal
end Kawasaki
