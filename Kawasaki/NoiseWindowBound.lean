import Kawasaki.ObservedUniform

/-! A bound uniform in the start time for each individual lattice with positive rates. -/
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

theorem window_bound (ha : Stable K Q θ) (δ : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ a, AllLp μ (maxNoise K β θ Q δ X a) ∧
      ∀ p : ℝ, 1 ≤ p → lpNorm (maxNoise K β θ Q δ X a) (ENNReal.ofReal p) μ ≤ B := by
  have hy := h.driven ha.positive (component K β θ Q δ)
  obtain ⟨C,_,hb⟩ := hy.bounded
  let f (u : Config (Grid N) × (Directions N → ℝ)) := noise K δ (u.1,synthesize N u.2)
  have hf : Continuous f := (noise_cont K δ).comp (continuous_fst.prodMk
    ((synthesize N).continuous.comp continuous_snd))
  obtain ⟨B,hB⟩ := ((isCompact_univ (X := Config (Grid N))).prod
    (isCompact_closedBall (0 : Directions N → ℝ) C)).exists_bound_of_continuousOn hf.continuousOn
  let M := magnitude K δ X (remainder K β θ Q δ X)
  have hu (t w) : |M t w| ≤ max B 0 := by
    rw [abs_of_nonneg (show 0 ≤ M t w from norm_nonneg _)]
    exact (hB (X t w,responses X (decay K Q θ) (component K β θ Q δ) t w)
      ⟨Set.mem_univ _,Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hb _ _)⟩).trans
        (le_max_left _ _)
  refine ⟨max B 0,le_max_right _ _,fun a => ?_⟩
  have hab : a ≤ a+1 := by linarith
  have hr : RegularOn M a (a+1) := by
    refine ⟨fun w r _ => ?_,fun w => ⟨_,fun t _ => hu t w⟩⟩
    obtain ⟨c,hc,he⟩ := (h.regular w).1 r
    have hv : Continuous (fun t => ‖f (X r w,responses X (decay K Q θ)
        (component K β θ Q δ) t w)‖) :=
      hf.norm.comp (continuous_const.prodMk (hy.continuous w))
    apply hv.continuousWithinAt.congr_of_eventuallyEq _ rfl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc)] with t ht ht'
    unfold M magnitude
    rw [show X t w = X r w from he _ ht ht']
    rfl
  have hm : Measurable (maxNoise K β θ Q δ X a) :=
    hr.measurable hab fun t _ => (noise_cont K δ).norm.measurable.comp
      (observed_stationary h θ δ t).1
  have hl (w) : ‖maxNoise K β θ Q δ X a w‖ ≤ max B 0 := by
    change ‖peak M a (a+1) w‖ ≤ max B 0
    rw [Real.norm_of_nonneg (hr.nonneg hab w)]
    exact peak_le hab fun t _ => hu t w
  have hi : AllLp μ (maxNoise K β θ Q δ X a) :=
    fun _ _ => MemLp.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hl)
  refine ⟨hi,fun p hp => lower_lp hi (le_max_right _ _) (zero_lt_one.trans_le hp) (Nat.le_ceil p) ?_⟩
  apply le_trans (integral_mono ((hi.norm_rpow (Nat.cast_nonneg ⌈p⌉₊)).congr
    (ae_of_all _ fun w => Real.rpow_natCast _ _)) (integrable_const ((max B 0)^⌈p⌉₊))
      fun w => pow_le_pow_left₀ (norm_nonneg _) (hl w) _)
  simp

end Kawasaki.Auxiliary

