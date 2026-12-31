import Kawasaki.CriticalBump

/-! An explicit witness of every kernel condition in the critical regime. -/
open MeasureTheory Set Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki
variable {F : Plane → ℝ} {R a : ℝ}
open scoped Real
namespace CriticalProfile

def witness (x : Plane) := bump (radiusSq x) / (∫ y : Plane, bump (radiusSq y))

theorem witness_support : tsupport witness ⊆ {x | radiusSq x ≤ 7} := by
  have hr : Continuous radiusSq := by unfold radiusSq; fun_prop
  apply closure_minimal _ (isClosed_le hr continuous_const)
  intro x hx
  change witness x ≠ 0 at hx
  exact not_lt.mp fun h => hx (by rw [witness,bump_zero (le_of_lt h),zero_div])

theorem witness_profile : CriticalProfile witness := by
  have hr : ContDiff ℝ ∞ radiusSq := by unfold radiusSq; fun_prop
  have hf : ContDiff ℝ ∞ witness := (bump_smooth.comp hr).div_const _
  have hpos := lt_of_lt_of_le zero_lt_one lower_mass
  have hs (x) (hx : x ∈ tsupport witness) : radiusSq x < 9 :=
    lt_of_le_of_lt (witness_support hx) (by norm_num)
  refine ⟨⟨hf.continuous,fun _ => div_nonneg (Real.smoothTransition.nonneg _) hpos.le,
    ?_,?_,?_⟩,hf,hs,?_,?_⟩
  · intro x y he
    rw [witness,witness,show radiusSq x = radiusSq y from he]
  · intro x hx
    have he := hs x (subset_closure (s := Function.support witness) hx)
    exact he.le.trans (by norm_num)
  · unfold witness
    rw [integral_div,div_self hpos.ne']
  · exact fun x => (div_le_one hpos).mpr ((Real.smoothTransition.le_one _).trans lower_mass)
  simp only [witness,← mul_div_assoc]
  rw [integral_div,bump_moment,mul_div_cancel_right₀ _ hpos.ne']

end CriticalProfile

end Kawasaki

