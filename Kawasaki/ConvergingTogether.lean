import Kawasaki.ClosedPortmanteau

/-! A converging-together argument for a sequence of cutoff functionals.
The bounds on the bad sets may use outer probability. Only continuity at
almost every limiting path is required. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki
variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {W : Type} [MeasurableSpace W]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {P : Measure W} [IsProbabilityMeasure P]
    {E D : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
    {X : ∀ n, Ω n → E} {Y : W → E} {A : ∀ n, Ω n → D} {B : W → D}

def ApproxLaw (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → E)
    (P : Measure W) (Y : W → E) (A : ∀ n, Ω n → D) (B : W → D) :=
  (∀ n, Measurable (A n)) ∧ Measurable B ∧ ∃ f : ℕ → E → D,
    (∀ j, ∀ᵐ w ∂P, ContinuousAt (f j) (Y w)) ∧
    (∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      (μ n).real {w | δ < dist (A n w) (f j (X n w))} ≤ ε) ∧
    (∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      P.real {w | δ < dist (B w) (f j (Y w))} ≤ ε)

theorem real_event_bound {A B C : Set W} (h : ∀ᵐ w ∂P, w ∈ A → w ∈ B ∨ w ∈ C) :
    P.real A ≤ P.real B + P.real C := by
  have hu : P A ≤ P (B ∪ C) := measure_mono_ae h
  exact (ENNReal.toReal_mono (measure_ne_top _ _) hu).trans (measureReal_union_le _ _)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace D] [BorelSpace D] in
theorem approx_closure {F : Set D} {f : E → D} {x : E} {y : D} {δ : ℝ} (hδ : 0 < δ)
    (hx : x ∈ closure (f ⁻¹' Metric.thickening (δ/2) F))
    (hf : ContinuousAt f x) (hy : dist y (f x) ≤ δ/4) : y ∈ Metric.thickening δ F := by
  obtain ⟨r,hr,he⟩ := Metric.continuousAt_iff.mp hf (δ/4) (by positivity)
  obtain ⟨z,hz,hxz⟩ := Metric.mem_closure_iff.mp hx r hr
  obtain ⟨w,hw,hzw⟩ := Metric.mem_thickening_iff.mp (show f z ∈ _ from hz)
  have h1 := he ((dist_comm _ _).trans_lt hxz)
  rw [dist_comm] at h1
  exact Metric.mem_thickening_iff.mpr ⟨w,hw,by
    linarith [dist_triangle y (f x) w,dist_triangle (f x) (f z) w]⟩

theorem ApproxLaw.weak (h : ApproxLaw μ X P Y A B) (hl : WeakLimit μ X P Y) :
    WeakLimit μ A P B := by
  obtain ⟨ha,hb,f,hc,hu,hv⟩ := h
  apply weak_of_closed ha hb
  intro F hf ε hε
  have hp : 0 < ε/4 := by positivity
  obtain ⟨δ,hd,he⟩ := small_thickening (P := P) hf hb hp
  have hd' : 0 < δ/4 := by positivity
  obtain ⟨j,hj,hj'⟩ := ((hu _ hd' _ hp).and (hv _ hd' _ hp)).exists
  let C := closure (f j ⁻¹' Metric.thickening (δ/2) F)
  have hb' : P.real (Y ⁻¹' C) ≤ P.real (B ⁻¹' Metric.thickening δ F) +
      P.real {w | δ/4 < dist (B w) (f j (Y w))} := by
    apply real_event_bound
    filter_upwards [hc j] with w hw hmem
    exact or_iff_not_imp_right.mpr fun hbad => approx_closure hd hmem hw (le_of_not_gt hbad)
  filter_upwards [hj,hl.on_closed (show IsClosed C from isClosed_closure) hp] with n hn hn'
  have ha' : (μ n).real (A n ⁻¹' F) ≤ (μ n).real (X n ⁻¹' C) +
      (μ n).real {w | δ/4 < dist (A n w) (f j (X n w))} := by
    apply real_event_bound
    apply ae_of_all
    intro w hw
    apply or_iff_not_imp_right.mpr
    intro hbad
    have hdw : dist (A n w) (f j (X n w)) ≤ δ/4 := le_of_not_gt hbad
    apply subset_closure
    exact Metric.mem_thickening_iff.mpr ⟨A n w,hw,
      (dist_comm _ _).trans_lt (hdw.trans_lt (by linarith))⟩
  linarith

end Kawasaki
