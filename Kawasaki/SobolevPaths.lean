import Kawasaki.FurtherLimit
import Kawasaki.SobolevEmbedding

/-! §8. Use a common time change for both path metrics. FourierL2
represents H^s by multiplication by the s-dependent square-root weight. -/
open MeasureTheory Filter Set
open scoped Topology NNReal
noncomputable section
namespace Kawasaki

namespace DPath
variable {T : ℝ} {E D : Type} [MetricSpace E] [MetricSpace D] {c : ℝ≥0} {g : E → D}
    (hg : LipschitzWith c g)

def post (hg : LipschitzWith c g) (f : DPath T E) : DPath T D where
  val := g ∘ f.val
  right t := hg.continuous.continuousAt.comp_continuousWithinAt (f.right t)
  left t := by
    obtain ⟨x,hx⟩ := f.left t
    exact ⟨g x,(hg.continuous.tendsto x).comp hx⟩
  bounded := (hg.isBounded_image f.bounded).subset
    (by rintro _ ⟨t,rfl⟩; exact ⟨_,mem_range_self t,rfl⟩)

theorem post_continuous : Continuous (post (T := T) hg) := by
  refine Metric.continuous_iff.mpr fun f ε hε =>
    ⟨ε/(c+1),by positivity,fun k hk => ?_⟩
  obtain ⟨r,⟨hr,e,he⟩,he'⟩ := exists_lt_of_csInf_lt (some_match k f) hk
  have hu : (c+1:ℝ)*r < ε := (lt_div_iff₀' (by positivity)).mp he'
  refine lt_of_le_of_lt (Match.bound (show Match (post hg k) (post hg f) ((c+1:ℝ)*r) from ?_)) hu
  refine ⟨by positivity,e,fun t => ⟨(he t).1.trans ?_,(hg.dist_le_mul _ _).trans ?_⟩⟩
  · nlinarith [c.coe_nonneg]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (he t).2 dist_nonneg (by positivity)

end DPath

variable {ρ : Plane → ℝ} (H : Cutoff ρ) {T s : ℝ}
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)]
    {W : Type} [MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]

theorem sobolev_lipschitz (hs : 0 < s) :
    LipschitzWith ⟨Real.sqrt (sobCost (-s) (-(s/2))),by positivity⟩
      (intoSob H (show -s < -(s/2) by linarith)) :=
  lipschitzWith_iff_norm_sub_le.mpr (intoSob_lipschitz H _)

def sobolevPath (hs : 0 < s) : DPath T (Little H (-(s/2))) → DPath T FourierL2 :=
  DPath.post (sobolev_lipschitz H hs)

theorem sobolevPath_coeff (hs : 0 < s) (f : DPath T (Little H (-(s/2)))) (t : Window T) :
    ((sobolevPath H hs f t) : Spectrum) = sobScaled (-s) (coeff H _ (f t)) := rfl

theorem sobolev_limit (hs : 0 < s)
    {X : ∀ n, Ω n → DPath T (Little H (-(s/2)))} {Y : W → DPath T (Little H (-(s/2)))}
    (hl : WeakLimit μ X P Y) :
    WeakLimit μ (fun n w => sobolevPath H hs (X n w)) P (sobolevPath H hs ∘ Y) :=
  hl.continuous (DPath.post_continuous _)

end Kawasaki
