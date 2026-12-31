import Kawasaki.ReceivedNoise

/-! The orthogonal complement of the future gradient tests, inside
the future subspace, is perpendicular to every gradient test. -/
open MeasureTheory Set Submodule
open scoped NNReal InnerProductSpace
noncomputable section
namespace Kawasaki
variable {a d : ℝ} {s t : ℝ≥0} {x : SpaceTime}

def signalFamily (a d : ℝ) (i : Probe × ℝ≥0) := sigmaStar a d • i.1.direction i.2
def laterFamily (a d : ℝ) (s : ℝ≥0) (i : Probe × ℝ≥0) :=
  signalFamily a d (i.1,max s i.2) - signalFamily a d (i.1,s)

theorem signalFamily_eq (a d : ℝ) (p : Probe) (t : ℝ≥0) :
    signalFamily a d (p,t) = p.signal a d t.val := by
  unfold signalFamily Probe.signal
  rw [show t.val.toNNReal = t from Subtype.ext (Real.coe_toNNReal _ t.property)]

theorem laterFamily_after (a d : ℝ) (s : ℝ≥0) (i : Probe × ℝ≥0) :
    AfterTime s.val (laterFamily a d s i) := by
  rw [laterFamily,signalFamily_eq,signalFamily_eq]
  exact i.1.signal_after a d s.property (show s ≤ max s i.2 from le_max_left _ _)

theorem AfterTime.perp (hx : AfterTime s.val x) (p : Probe) (a d : ℝ) (ht : t ≤ s) :
    inner ℝ (signalFamily a d (p,t)) x = 0 := by
  rw [signalFamily,real_inner_smul_left,random_inner]
  have he : (fun z => p.direction t z * x z) =ᵐ[spaceTimeMeasure] 0 := by
    filter_upwards [hx,(p.negGrad_lp t).coeFn_toLp] with z hz hp
    by_cases hs : z.1 ≤ s.val
    · rw [hz hs,mul_zero]; rfl
    · have ht' : z.1 ∉ Icc 0 t.val := fun h => hs (h.2.trans ht)
      rw [Probe.direction,hp,Probe.negGrad,timeIndicator,indicator_of_notMem ht',zero_mul,zero_mul]
      rfl
  rw [integral_congr_ae he]
  simp

theorem generated_perp {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y : ι → E} {z : E} (h : ∀ i, inner ℝ (y i) z = 0) :
    z ∈ (Isonormal.generated y)ᗮ := by
  have hl : Isonormal.generated y ≤ (ℝ ∙ z)ᗮ := by
    apply topologicalClosure_minimal _ _ (isClosed_orthogonal _)
    exact span_le.mpr (range_subset_iff.mpr fun i => mem_orthogonal_singleton_iff_inner_left.mpr (h i))
  exact (mem_orthogonal _ _).mpr fun _ hv => mem_orthogonal_singleton_iff_inner_left.mp (hl hv)

theorem AfterTime.split (hx : AfterTime s.val x) (a d : ℝ) :
    ∃ y ∈ Isonormal.generated (laterFamily a d s), x - y ∈ (Isonormal.generated (signalFamily a d))ᗮ := by
  let V := Isonormal.generated (laterFamily a d s)
  haveI : CompleteSpace V :=
    (span ℝ (range (laterFamily a d s))).isClosed_topologicalClosure.completeSpace_coe
  let y := V.starProjection x
  have hy : y ∈ V := (V.orthogonalProjection x).property
  have hz : x - y ∈ Vᗮ := sub_starProjection_mem_orthogonal _
  have hp (p : Probe) (t : ℝ≥0) (ht : t ≤ s) :
      inner ℝ (signalFamily a d (p,t)) (x-y) = 0 := by
    have he : signalFamily a d (p,t) ∈ Vᗮ := generated_perp (fun i =>
      (real_inner_comm _ _).trans ((laterFamily_after a d s i).perp p a d ht))
    rw [inner_sub_right,hx.perp p a d ht,(mem_orthogonal' _ _).mp he y hy,sub_zero]
  refine ⟨y,hy,generated_perp ?_⟩
  rintro ⟨p,t⟩
  rcases le_total t s with ht|ht
  · exact hp p t ht
  have he := (mem_orthogonal _ _).mp hz _ (Isonormal.generator (laterFamily a d s) (p,t)).property
  change inner ℝ (laterFamily a d s (p,t)) (x-y) = 0 at he
  simp only [laterFamily,max_eq_right ht,inner_sub_left,hp p s le_rfl,sub_zero] at he
  exact he

end Kawasaki
