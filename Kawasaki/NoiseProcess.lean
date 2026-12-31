import Kawasaki.NoiseSpatial

/-! Time regularity and one-time law of the fluctuation. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c C R V T s t : ℝ} {i : Frequency}
    {f g y z : Grid N → ℝ} {σ τ : Config (Grid N)} {m : ℤ}
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config (Grid N)} {Y : ℝ → Ω → Grid N → ℝ}
    {hm : |m| ≤ (Fintype.card (Grid N) : ℤ)}
    {hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]} {hQ : 0 ≤ Q}
    {h : Chain (K.auxStationary β hQ m hm hp) μ X}

def magnitude (K : Kac (Grid N)) (δ : ℝ) (X : ℝ → Ω → Config (Grid N))
    (Y : ℝ → Ω → Grid N → ℝ) (s : ℝ) (w : Ω) :=
  ‖noise K δ (X s w,Y s w)‖

variable (hy : Driven h Y (velocity K β θ Q δ))
include hy

omit [IsProbabilityMeasure μ] in
theorem magnitude_adapted (s : ℝ) : Measurable[h.past s] (magnitude K δ X Y s) :=
  (noise_cont K δ).norm.measurable.comp ((h.adapted_state (le_refl s)).prodMk (hy.adapted s))

omit [IsProbabilityMeasure μ] in
theorem magnitude_bound : ∃ C, 0 ≤ C ∧ ∀ t w, magnitude K δ X Y t w ≤ C := by
  obtain ⟨A,ha,hb⟩ := hy.bounded
  obtain ⟨D,hd⟩ := ((Set.finite_univ (α := Config (Grid N))).isCompact.prod
    (isCompact_closedBall (0 : Grid N → ℝ) A)).exists_bound_of_continuousOn
      (noise_cont K δ).continuousOn
  exact ⟨max D 0,le_max_right _ _,fun t w =>
    (hd (X t w,Y t w) ⟨Set.mem_univ _,by
      rw [Metric.mem_closedBall,dist_zero_right]; exact hb _ _⟩).trans (le_max_left _ _)⟩

omit [IsProbabilityMeasure μ] in
theorem magnitude_regular (a b : ℝ) : RegularOn (magnitude K δ X Y) a b := by
  obtain ⟨C,_,hc⟩ := magnitude_bound hy
  refine ⟨fun w r _ => ?_,fun w => ⟨C,fun t _ => ?_⟩⟩
  · obtain ⟨c,hc,he⟩ := (h.regular w).1 r
    have hv : Continuous (fun t => ‖noise K δ (X r w,Y t w)‖) :=
      (noise_cont K δ).norm.comp (continuous_const.prodMk (hy.continuous w))
    apply hv.continuousWithinAt.congr_of_eventuallyEq _ rfl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc)] with t ht ht'
    unfold magnitude
    rw [show X t w = X r w from he _ ht ht']
  rw [magnitude,abs_of_nonneg (norm_nonneg _)]
  exact hc t w

theorem magnitude_laplace (hc : ∀ w, ∑ x, Y 0 w x = 0)
    (hm' : |(m:ℝ)/Fintype.card (Grid N)| ≤ 1/2) (hβ : |β| ≤ 2)
    (hd : 0 < δ) (hq : Q = Fintype.card (Grid N)*δ^2)
    (hk : K.TranslationInvariant) (ha : Stable K Q θ)
    (hl : ∑ k, |K.symbol k| ≤ Fintype.card (Grid N)*δ/4)
    (hv : ∑ i ∈ freqBox N, K.auxVariance Q θ i ≤ V) (t : ℝ) :
    (∫ w, exp (magnitude K δ X Y t w) ∂μ) ≤ spatialCost N V := by
  let F (w : State N) := exp ‖noise K δ w‖
  have hF : Measurable F := (noise_cont K δ).norm.measurable.exp
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (hy.pair 0).aemeasurable
  have he := (steady h hy hc).spatial hm' hβ hd hq hk ha hl hv
  rw [← hy.stationary t] at he
  exact (integral_map (hy.pair t).aemeasurable hF.aestronglyMeasurable).symm.le.trans he

end Kawasaki.Auxiliary
