import Kawasaki.EnergyNormSlope

/-! Directional derivatives for both signs, with sharp norm and direction stability bounds. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
namespace Kawasaki.Energy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y v w : E}
  {f g : ℝ → E} {a b c r u : ℝ} {S : Set ℝ}


def normDirection (S : Set ℝ) (x v : E) := derivWithin (normRay x v) S 0

theorem normDirection_le (x v : E) :
    normDirection (Iio 0) x v ≤ normDirection (Ioi 0) x v :=
  (normRay_convex x v).leftDeriv_le_rightDeriv_of_mem_interior (by simp)

theorem normRay_deriv (x v : E) (hS : S = Ioi 0 ∨ S = Iio 0) :
    HasDerivWithinAt (normRay x v) (normDirection S x v) S 0 := by
  rcases hS with rfl|rfl
  · exact (normRay_convex x v).hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
  exact (normRay_convex x v).hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)

theorem ray_deriv (x v : E) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

theorem norm_curve_deriv (hf : HasDerivAt f v 0) (he : f 0 = x)
    (hS : S = Ioi 0 ∨ S = Iio 0) :
    HasDerivWithinAt (fun t => ‖f t‖) (normDirection S x v) S 0 :=
  norm_tangent hf (ray_deriv x v) (by simp [he]) (normRay_deriv x v hS)

theorem normDirection_bound (x v : E) (hS : S = Ioi 0 ∨ S = Iio 0) :
    |normDirection S x v| ≤ ‖v‖ := by
  have hn : NeBot (𝓝[S \ {0}] 0) := by
    rcases hS with rfl|rfl
    · rw [Set.diff_singleton_eq_self self_notMem_Ioi]
      infer_instance
    rw [Set.diff_singleton_eq_self self_notMem_Iio]
    infer_instance
  have hx := hasDerivWithinAt_iff_tendsto_slope.mp (normRay_deriv x v hS)
  have hy := hasDerivWithinAt_iff_tendsto_slope.mp
    ((ray_deriv x v).hasDerivWithinAt (s := S))
  rw [← Real.norm_eq_abs]
  exact le_of_tendsto_of_tendsto hx.norm hy.norm (Eventually.of_forall
    (norm_slope_le (fun t : ℝ => x + t • v)))

theorem normDirection_sub (x v w : E) (hS : S = Ioi 0 ∨ S = Iio 0) :
    |normDirection S x v - normDirection S x w| ≤ ‖v-w‖ := by
  have hn : NeBot (𝓝[S \ {0}] 0) := by
    rcases hS with rfl|rfl
    · rw [Set.diff_singleton_eq_self self_notMem_Ioi]
      infer_instance
    rw [Set.diff_singleton_eq_self self_notMem_Iio]
    infer_instance
  have hx (v : E) := hasDerivWithinAt_iff_tendsto_slope.mp (normRay_deriv x v hS)
  have hy (v : E) := hasDerivWithinAt_iff_tendsto_slope.mp
    ((ray_deriv x v).hasDerivWithinAt (s := S))
  rw [← Real.norm_eq_abs]
  exact le_of_tendsto_of_tendsto ((hx v).sub (hx w)).norm ((hy v).sub (hy w)).norm
    (Eventually.of_forall (norm_slope_compare (f := fun t : ℝ => x + t • v)
      (g := fun t : ℝ => x + t • w) (by simp)))

theorem combine_sides {h : ℝ → ℝ}
    (hl : HasDerivWithinAt h a (Iio 0) 0) (hr : HasDerivWithinAt h a (Ioi 0) 0) :
    HasDerivAt h a 0 := by
  have hh := hl.Iic_of_Iio.union hr.Ici_of_Ioi
  rwa [Iic_union_Ici,hasDerivWithinAt_univ] at hh

end Kawasaki.Energy

