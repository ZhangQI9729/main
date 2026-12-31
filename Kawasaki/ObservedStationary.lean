import Kawasaki.Preparation

/-! Stationarity of the full vector of responses at any deterministic time. -/
open MeasureTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open JumpSystem Refresh
variable {N : ℕ} {K : Kac (Grid N)} {β θ δ Q c B : ℝ} {m : ℤ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ → Ω → Config (Grid N)}
    {hm : |m| ≤ (Fintype.card (Grid N) : ℤ)}
    {hp : m ≡ (Fintype.card (Grid N) : ℤ) [ZMOD 2]} {hQ : 0 ≤ Q}

variable (h : Chain (K.auxStationary β hQ m hm hp) μ X)

include h

theorem observed_stationary (θ δ t : ℝ) :
    Measurable (observed K β θ Q δ X t) ∧
    μ.map (observed K β θ Q δ X t) = μ.map (observed K β θ Q δ X 0) := by
  let F (w : StepSample (Config (Grid N))) : State N :=
    (w.val 0,synthesize N (fun j => Chain.readPast (decay K Q θ j)
      (component K β θ Q δ j) w))
  have hm : Measurable F := ((measurable_pi_apply 0).comp measurable_subtype_coe).prodMk
    ((synthesize N).continuous.measurable.comp (measurable_pi_lambda _ fun j =>
      Chain.readPast_meas _ (component K β θ Q δ j)))
  have he (s) : observed K β θ Q δ X s = F ∘ h.shifted s := by
    funext w
    refine Prod.ext ?_ (congrArg (synthesize N) (funext fun j => h.response_read _ _ _ w))
    change X s w = X (s+0) w
    rw [add_zero]
  rw [he,he,← Measure.map_map hm (h.shifted_meas _),← Measure.map_map hm (h.shifted_meas _),
    h.shifted_law t 0]
  exact ⟨hm.comp (h.shifted_meas t),rfl⟩

theorem observed_mem (ha : Stable K Q θ) (δ t : ℝ) {G : State N → ℝ} (hg : Continuous G) :
    AllLp μ (fun w => G (observed K β θ Q δ X t w)) := by
  have hy := h.driven ha.positive (component K β θ Q δ)
  obtain ⟨C,_,hb⟩ := hy.bounded
  let f (u : Config (Grid N) × (Directions N → ℝ)) := G (u.1,synthesize N u.2)
  have hf : Continuous f := hg.comp (continuous_fst.prodMk
    ((synthesize N).continuous.comp continuous_snd))
  obtain ⟨B,hB⟩ := ((isCompact_univ (X := Config (Grid N))).prod (isCompact_closedBall (0 : Directions N → ℝ) C)).exists_bound_of_continuousOn hf.continuousOn
  apply (AllLp.const (μ := μ) (1 : ℝ)).mono
    ((hg.measurable.comp (observed_stationary h θ δ t).1).aestronglyMeasurable) (C := B)
  intro w
  rw [norm_one,mul_one]
  exact hB (X t w,responses X (decay K Q θ) (component K β θ Q δ) t w)
    ⟨Set.mem_univ _,Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hb _ _)⟩

end Kawasaki.Auxiliary

