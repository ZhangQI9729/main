import Kawasaki.ChaosTest

/-! Remove one factor by averaging over a second independent copy. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology
noncomputable section
namespace Kawasaki.Chaos
variable {ι τ Ω : Type} [Fintype ι] {u : ι → ℝ} {m p : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v B : ℝ} {X : Ω → ℝ}

variable (S : Finset τ) (A : τ → ι → ℝ) (c : τ → ℝ)
    (hu : ∀ i, 0 ≤ u i)
include hu

theorem turn_lp (m : ℕ) (x : ι → ℝ) :
    AllLp (normalProduct u) (fun y => crossed (doubled u) m S A c (turn _ (x,y))) := by
  have he (y : ι → ℝ) : turn _ (x,y) = (x-y,x+y) := rfl
  simp only [crossed,he,lin_sub,lin_add]
  exact AllLp.finset S fun i _ => (AllLp.const _).mul
    (((AllLp.const _).add (lin_lp hu _)).mul (((AllLp.const _).sub (lin_lp hu _)).hermite _ _))

theorem turn_average (hm : m ≤ 3) (x : ι → ℝ) :
    (∫ y, crossed (doubled u) m S A c (turn _ (x,y)) ∂normalProduct u) =
      test u (m+1) S A c x := by
  have he (y : ι → ℝ) : turn _ (x,y) = (x-y,x+y) := rfl
  simp only [crossed,he,lin_sub,lin_add,cov_double]
  rw [integral_finset_sum]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [integral_const_mul,split_hermite (lin_law hu _) (cov_self hu _) hm]
  · exact fun _ _ => ((AllLp.const _).mul
      (((AllLp.const _).add (lin_lp hu _)).mul
        (((AllLp.const _).sub (lin_lp hu _)).hermite _ _))).integrable

theorem compare_moment (hm : m ≤ 3) (p : ℕ) :
    (∫ x, test u (m+1) S A c x ^ (2*p) ∂normalProduct u) ≤
      ∫ x, ∫ y, crossed (doubled u) m S A c (x,y) ^ (2*p) ∂normalProduct (doubled u)
        ∂normalProduct (doubled u) := by
  let g := fun z => crossed (doubled u) m S A c z ^ (2*p)
  have hg : Integrable g ((normalProduct (doubled u)).prod (normalProduct (doubled u))) :=
    ((crossed_lp S A c (double_nonneg hu) m).npow _).integrable
  have hi := ((rotation hu).integrable_comp hg.aestronglyMeasurable).mpr hg
  rw [← integral_prod g hg,← (rotation hu).map_eq,
    integral_map (rotation hu).measurable.aemeasurable
      ((rotation hu).map_eq.symm ▸ hg.aestronglyMeasurable : AEStronglyMeasurable g _),
    integral_prod (fun x => g (turn (ι → ℝ) x)) hi]
  apply integral_mono (((test_lp S A c hu _).npow _).integrable) hi.integral_prod_left
  intro x
  dsimp only
  rw [← turn_average S A c hu hm]
  exact jensen (turn_lp S A c hu m x) p

end Kawasaki.Chaos
