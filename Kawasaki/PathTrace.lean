import Kawasaki.PathEvaluation

/-! Rational observations together with the terminal value determine
a càdlàg path. On a countable union of compact charts this suffices
for Borel measurability without assuming a Polish structure on D. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T : ℝ} (hT : 0 ≤ T) {E : Type} [MetricSpace E]

def trace (hT : 0 ≤ T) (f : DPath T E) (q : ℚ) := f (clipRat hT q)

theorem trace_injective : Function.Injective (trace (E := E) hT) := by
  intro f g he
  apply ext
  intro t
  rcases t.property.2.eq_or_lt with ht|ht
  · obtain ⟨q,hq⟩ := exists_rat_gt T
    have ht' : clipRat hT q = t := Subtype.ext (by
      simp only [clipRat,min_eq_right (hq.le.trans (le_max_right _ _)),ht])
    rw [← ht']
    exact congrFun he q
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  by_contra! h
  obtain ⟨a,ha,hA⟩ := Metric.continuousWithinAt_iff.mp (f.right t) _ (half_pos h)
  obtain ⟨b,hb,hB⟩ := Metric.continuousWithinAt_iff.mp (g.right t) _ (half_pos h)
  obtain ⟨q,hq,hu⟩ := near_rat ht (lt_min ha hb)
  have h1 := hA hq.le (lt_min_iff.mp hu).1
  have h2 := hB hq.le (lt_min_iff.mp hu).2
  rw [show f (clipRat hT q) = g (clipRat hT q) from congrFun he q,dist_comm] at h1
  linarith [dist_triangle (f t) (g (clipRat hT q)) (g t)]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem trace_compact {K : Set (DPath T E)} (hk : IsCompact K) :
    MeasurableEmbedding (fun f : K => trace hT f.val) := by
  letI := isCompact_iff_compactSpace.mp hk
  exact coordinate_embedding (fun q => (eval_measurable (clipRat hT q)).comp measurable_subtype_coe)
    ((trace_injective hT).comp Subtype.val_injective)

include hT in
theorem measurable_of_charts {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]
    {Y : Ω → DPath T E} {K : ι → Set (DPath T E)} (hk : ∀ i, IsCompact (K i))
    (he : ∀ w, ∃ i, Y w ∈ K i) (hm : ∀ t, Measurable (fun w => Y w t)) : Measurable Y := by
  have ht : Measurable (fun w => trace hT (Y w)) :=
    measurable_pi_lambda _ fun q => hm (clipRat hT q)
  intro S hS
  have hu : Y ⁻¹' S = ⋃ i, (fun w => trace hT (Y w)) ⁻¹'
      ((fun f : K i => trace hT f.val) '' (Subtype.val ⁻¹' S)) := by
    ext w
    rw [mem_iUnion]
    constructor
    · intro hw
      obtain ⟨i,hi⟩ := he w
      exact ⟨i,⟨Y w,hi⟩,hw,rfl⟩
    rintro ⟨i,f,hf,hfe⟩
    change Y w ∈ S
    exact (trace_injective hT hfe) ▸ (show f.val ∈ S from hf)
  rw [hu]
  exact MeasurableSet.iUnion fun i => ht ((trace_compact hT (hk i)).measurableSet_image'
    (hS.preimage measurable_subtype_coe))

end Kawasaki.DPath
