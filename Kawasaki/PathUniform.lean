import Kawasaki.ClockLimit

/-! Càdlàg paths are preserved by order isomorphisms and by uniform limits with values in a complete space. -/
open Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T r s : ℝ} {E : Type} [MetricSpace E]

def retime (f : DPath T E) (e : Clock T) : DPath T E where
  val := f.val ∘ e
  right t := (f.right (e t)).comp (f := e)
    (e.continuous.continuousWithinAt) (fun _ hx => e.monotone hx)
  left t := by
    obtain ⟨z,hz⟩ := f.left (e t)
    refine ⟨z,hz.comp (tendsto_nhdsWithin_iff.mpr
      ⟨e.continuous.continuousWithinAt,?_⟩)⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact e.strictMono hu
  bounded := f.bounded.subset (range_comp_subset_range _ _)

theorem uniform_at {ι : Type} {x : ℕ → ι → E} {y : ι → E} {z : ℕ → E} {a : E} {l : Filter ι}
    (hy : ∀ n i, dist (x n i) (y i) ≤ radius n)
    (hz : ∀ n, Tendsto (x n) l (𝓝 (z n))) (ha : Tendsto z atTop (𝓝 a)) :
    Tendsto y l (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h : 0 < ε/3 := by positivity
  obtain ⟨n,h₁,h₂⟩ := ((radius_zero.eventually (gt_mem_nhds h)).and
    (Metric.tendsto_nhds.mp ha _ h)).exists
  filter_upwards [Metric.tendsto_nhds.mp (hz n) _ h] with i hi
  exact lt_of_le_of_lt (dist_triangle_left _ _ (x n i)) (by
    linarith [hy n i,dist_triangle (x n i) (z n) a])

theorem uniform_path [CompleteSpace E] {x : ℕ → DPath T E}
    (hx : ∀ t n m, n ≤ m → dist (x n t) (x m t) ≤ radius n) :
    ∃ y : DPath T E, ∀ n t, dist (x n t) (y t) ≤ radius n := by
  choose y hy hb using fun t => rapid_limit (hx t)
  have hr (t) : ContinuousWithinAt y (Ici t) t :=
    uniform_at (x := fun n => (x n).val) (fun n i => hb i n)
      (fun n => (x n).right t) (hy t)
  have hl (t) : ∃ z, Tendsto y (𝓝[<] t) (𝓝 z) := by
    by_cases hn : (𝓝[<] t).NeBot
    · choose z hz using fun n => (x n).left t
      have hd (n m : ℕ) (h : n ≤ m) : dist (z n) (z m) ≤ radius n :=
        le_of_tendsto ((hz n).dist (hz m)) (Eventually.of_forall fun i => hx i n m h)
      obtain ⟨a,ha,_⟩ := rapid_limit hd
      exact ⟨a,uniform_at (x := fun n => (x n).val) (fun n i => hb i n) hz ha⟩
    rw [not_neBot.mp hn]
    exact ⟨y t,tendsto_bot⟩
  exact ⟨⟨y,hr,hl,cadlag_bounded hr hl⟩,fun n t => hb t n⟩

end Kawasaki.DPath

