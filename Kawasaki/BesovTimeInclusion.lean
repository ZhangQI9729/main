import Kawasaki.BesovDistribution
import Kawasaki.TimeClass

/-! The little space and its Bochner time space are isometric closed subspaces of the full spaces. -/
open MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
variable {ρ : Plane → ℝ} (H : Cutoff ρ) (s : ℝ)

include H in
theorem full_complete : CompleteSpace (Full ρ s) :=
  (full_closed H s).completeSpace_coe

variable (τ : Measure ℝ) (p : ℝ≥0∞)

def intoFullTime : Lp (Little H s) p τ → Lp (Full ρ s) p τ :=
  (intoFull H s).toContinuousLinearMap.compLp

theorem intoFullTime_ae (u : Lp (Little H s) p τ) :
    ∀ᵐ t ∂τ, intoFullTime H s τ p u t = intoFull H s (u t) :=
  (intoFull H s).toContinuousLinearMap.coeFn_compLp u

theorem intoFullTime_isometry [Fact (1 ≤ p)] : Isometry (intoFullTime H s τ p) := by
  intro x y
  rw [Lp.edist_def,Lp.edist_def]
  apply eLpNorm_congr_norm_ae
  filter_upwards [intoFullTime_ae H s τ p x,intoFullTime_ae H s τ p y] with t hx hy
  rw [Pi.sub_apply,Pi.sub_apply,hx,hy,← map_sub,LinearIsometry.norm_map]

theorem intoFullTime_closed [Fact (1 ≤ p)] :
    IsClosed (Set.range (intoFullTime H s τ p)) :=
  (intoFullTime_isometry H s τ p).isClosedEmbedding.isClosed_range

end Kawasaki

