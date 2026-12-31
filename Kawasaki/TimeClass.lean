import Kawasaki.DistributionWindowLift
import Kawasaki.SliceRepresentative

/-! Spacetime representatives from the L⁸ equivalence classes of e:solutionwick. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki
open TorusDist Comparison RealMode
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {ν A χ T M a d : ℝ}
    {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ m} {Y : FieldVersions H W} {G L : W × ℝ → Rough H}
    {D : ℝ → W → ClassicalDual}
local instance : Fact ((1:ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩

abbrev WickClass (H : Cutoff ρ) (W : Type) (T : ℝ) := W → Lp (Rough H) 8 (timeLaw T)

def LimitsInTime (P : Measure W) (D : ℝ → W → ClassicalDual) (c T : ℝ)
    (q : ℕ) (Z : WickClass H W T) : Prop :=
  TendstoInMeasure P (fun J => asTimeLp (timeLaw T) 8 (dualCut H D c q J)) atTop Z

variable {c : ℝ} {q : ℕ} {Z : WickClass H W T}

def TimeRepresentative (P : Measure W) (Z : WickClass H W T) (G : W × ℝ → Rough H) : Prop :=
  ∀ᵐ w ∂P, (Z w : ℝ → Rough H) =ᵐ[timeLaw T] (fun t => G (w,t))

omit [IsProbabilityMeasure P] in
theorem LimitsInTime.version (h : LimitsInTime P D c T q Z) (hm : Measurable G)
    (he : TimeRepresentative P Z G) : DualWickOn P D c T q G := by
  have hi : ∀ᵐ w ∂P, MemLp (fun t => G (w,t)) 8 (timeLaw T) :=
    he.mono fun w hw => (Lp.memLp (Z w)).ae_eq hw
  refine ⟨hm,hi,TendstoInMeasure.congr (fun _ => EventuallyEq.rfl) ?_ h⟩
  filter_upwards [he,hi] with w hw hi'
  rw [asTimeLp_eq hi']
  exact Lp.ext (hw.trans hi'.coeFn_toLp.symm)

omit [IsProbabilityMeasure P] in
theorem LimitsInTime.transfer (h : LimitsInTime P D c T q Z)
    (he : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, Y.asDual t w = D t w) :
    TendstoInMeasure P (fun J => asTimeLp (timeLaw T) 8
      (wickField H (-1) (-(1/8)) c q J ∘ Y.base)) atTop Z :=
  TendstoInMeasure.congr (dualCut_eq he c q) EventuallyEq.rfl h

theorem LimitsInTime.realize (h : LimitsInTime P D c T q Z)
    (he : ∀ᵐ w ∂P, ∀ t ∈ Icc 0 T, Y.asDual t w = D t w) :
    ∃ G : W × ℝ → Rough H, TimeRepresentative P Z G ∧ DualWickOn P D c T q G := by
  obtain ⟨G,hm,hg⟩ := slice_representative
    (fun _ => (wickField_cont _ _ _ _ _ _).measurable.comp (Y.joint zero_lt_one))
    (fun _ w => time_cont_lp
      ((wickField_cont _ _ _ _ _ _).comp (Y.state_cont zero_lt_one w)).continuousOn _)
    (h.transfer he)
  exact ⟨G,hg,h.version hm hg⟩

end Kawasaki

