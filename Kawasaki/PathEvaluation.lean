import Kawasaki.PathContinuous
import Kawasaki.Coordinates

/-! Evaluation is Borel at every time, including discontinuity
times. The proof uses visits to open sets at times just to the right. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
variable {T : ℝ} {E : Type} [MetricSpace E]

theorem open_visit {U : Set (Window T)} {V : Set E} (hu : IsOpen U) (hv : IsOpen V) :
    IsOpen {f : DPath T E | ∃ t ∈ U, f t ∈ V} := by
  apply Metric.isOpen_iff.mpr
  rintro f ⟨t,ht,he⟩
  obtain ⟨a,ha,hA⟩ := Metric.isOpen_iff.mp hu t ht
  obtain ⟨b,hb,hB⟩ := Metric.isOpen_iff.mp hv _ he
  refine ⟨min a b,lt_min ha hb,fun g hg => ?_⟩
  have hh := (dist_comm f g).trans_lt (Metric.mem_ball.mp hg)
  obtain ⟨e,he'⟩ := match_lt (f := f) (g := g) hh
  exact ⟨e t,hA (Metric.mem_ball.mpr ((dist_comm _ _).trans_lt (lt_min_iff.mp (he' t).1).1)),
    hB (Metric.mem_ball.mpr ((dist_comm _ _).trans_lt (lt_min_iff.mp (he' t).2).2))⟩

theorem eval_terminal {t : Window T} (ht : (t:ℝ) = T) :
    Continuous (fun f : DPath T E => f t) := by
  apply Metric.continuous_iff.mpr
  intro f ε hε
  refine ⟨ε,hε,fun g hg => ?_⟩
  obtain ⟨e,he⟩ := match_lt (f := g) (g := f) hg
  simpa only [last_fixed e ht] using (he t).2

def clipRat (hT : 0 ≤ T) (q : ℚ) : Window T :=
  ⟨min (max 0 q) T,le_min (le_max_left _ _) hT,min_le_right _ _⟩

theorem near_rat {t : Window T} (ht : (t:ℝ) < T) {r : ℝ} (hr : 0 < r) :
    ∃ q, t < clipRat (t.property.1.trans t.property.2) q ∧
      dist (clipRat (t.property.1.trans t.property.2) q) t < r := by
  obtain ⟨q,h1,h2⟩ := exists_rat_btwn (lt_min ht (lt_add_of_pos_right (t:ℝ) hr))
  obtain ⟨hl,hu⟩ := lt_min_iff.mp h2
  refine ⟨q,?_,?_⟩
  · change (t:ℝ) < min (max 0 (q:ℝ)) T
    exact lt_min (h1.trans_le (le_max_right _ _)) ht
  rw [Subtype.dist_eq,Real.dist_eq]
  simp only [clipRat,max_eq_right (t.property.1.trans h1.le),min_eq_left hl.le]
  rw [abs_of_pos (sub_pos.mpr h1)]
  linarith

theorem eval_measurable [MeasurableSpace E] [BorelSpace E] (t : Window T) :
    Measurable (fun f : DPath T E => f t) := by
  rcases t.property.2.eq_or_lt with ht|ht
  · exact (eval_terminal ht).measurable
  apply measurable_of_isClosed
  intro K hK
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let U (n : ℕ) := Ioi t ∩ Metric.ball t (r n)
  let V (n : ℕ) := Metric.thickening (r n) K
  have he : (fun f : DPath T E => f t) ⁻¹' K =
      ⋂ n, {f : DPath T E | ∃ s ∈ U n, f s ∈ V n} := by
    ext f
    rw [mem_preimage,mem_iInter]
    constructor
    · intro hf n
      obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp (f.right t) _ (hr n)
      obtain ⟨q,hq,hh⟩ := near_rat ht (lt_min hδ (hr n))
      exact ⟨_,⟨hq,(lt_min_iff.mp hh).2⟩,Metric.mem_thickening_iff.mpr
        ⟨_,hf,hd hq.le (lt_min_iff.mp hh).1⟩⟩
    intro hv
    apply hK.closure_subset
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp (f.right t) _ (half_pos hε)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_min hδ (half_pos hε))
    obtain ⟨s,⟨hs,hs'⟩,hh⟩ := hv n
    obtain ⟨z,hz,hz'⟩ := Metric.mem_thickening_iff.mp hh
    have h1 : dist (f t) (f s) < ε/2 :=
      (dist_comm _ _).trans_lt (hd (show t < s from hs).le ((Metric.mem_ball.mp hs').trans (lt_min_iff.mp hn).1))
    exact ⟨z,hz,(dist_triangle _ (f s) _).trans_lt
      ((add_lt_add h1 (hz'.trans (lt_min_iff.mp hn).2)).trans_eq (add_halves ε))⟩
  rw [he]
  exact MeasurableSet.iInter fun _ =>
    (open_visit (isOpen_Ioi.inter Metric.isOpen_ball) Metric.isOpen_thickening).measurableSet

end Kawasaki.DPath
