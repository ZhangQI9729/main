import Kawasaki.PathRate

/-! The composed changes of time converge uniformly to an order isomorphism of the entire closed interval. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T r s : ℝ} {E : Type} [MetricSpace E]

variable {e : ℕ → Clock T} (he : ∀ n, Control (e n) (decrement n))

include he in
theorem clock_converges :
    ∃ g : Clock T, ∀ n, Control ((clock e n).symm.trans g) (radius n) := by
  have h (x : Window T) (n m : ℕ) (hn : n ≤ m) :
      dist (clock e n x) (clock e m x) ≤ radius n := by
    simpa only [OrderIso.trans_apply,OrderIso.symm_apply_apply] using
      (clock_tail he n m hn).move (clock e n x)
  choose g hg hb using fun x => rapid_limit (h x)
  have hu : TendstoUniformly (fun n => ⇑(clock e n)) g atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [radius_zero.eventually (gt_mem_nhds hε)] with n hn x
    rw [dist_comm]
    exact (hb x n).trans_lt hn
  have hc : Continuous g := hu.continuous
    (Eventually.of_forall fun n => (clock e n).continuous).frequently
  have hl (n : ℕ) (x y : Window T) : dist (clock e n x) (clock e n y) ≤
      Real.exp (radius n) * dist (g x) (g y) := by
    apply ge_of_tendsto (((hg x).dist (hg y)).const_mul _)
    filter_upwards [eventually_ge_atTop n] with m hm
    simpa only [OrderIso.trans_apply,OrderIso.symm_apply_apply] using
      (clock_tail he n m hm).lower (clock e n x) (clock e n y)
  have hmono : StrictMono g := by
    intro x y hxy
    refine lt_of_le_of_ne (le_of_tendsto_of_tendsto (hg x) (hg y)
      (Eventually.of_forall fun n => (clock e n).monotone hxy.le)) ?_
    intro heq
    have hd := hl 0 x y
    rw [heq,dist_self,mul_zero] at hd
    exact hxy.ne ((clock e 0).injective (dist_le_zero.mp hd))
  have hsur : Function.Surjective g := by
    intro y
    obtain ⟨x,_,u,hU,hx⟩ := isCompact_univ.tendsto_subseq
      (fun n => mem_univ ((clock e n).symm y))
    refine ⟨x,dist_le_zero.mp ?_⟩
    apply le_of_tendsto_of_tendsto (((hc.tendsto x).comp hx).dist tendsto_const_nhds)
      (radius_zero.comp hU.tendsto_atTop)
    filter_upwards with k
    simpa only [OrderIso.apply_symm_apply,dist_comm y] using hb ((clock e (u k)).symm y) (u k)
  refine ⟨hmono.orderIsoOfSurjective g hsur,fun n => ?_⟩
  refine ⟨(radius_pos n).le,fun t => ?_,fun x y => ?_,fun x y => ?_⟩
  · simpa only [OrderIso.apply_symm_apply] using hb ((clock e n).symm t) n
  · apply le_of_tendsto ((hg ((clock e n).symm x)).dist (hg ((clock e n).symm y)))
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (clock_tail he n m hm).upper x y
  simpa only [OrderIso.apply_symm_apply] using hl n ((clock e n).symm x) ((clock e n).symm y)

end Kawasaki.DPath

