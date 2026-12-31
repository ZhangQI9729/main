import Kawasaki.DrivenTest

/-! Infinitesimal stationarity of the coupled dynamics. No claim
about a Markov property of the continuous component alone is used. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B Ω : Type} [Fintype S] [Fintype B] {J : JumpSystem S B}
    {ℓ : J.Schedule} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : ℝ → Ω → S}
    {p : S → ℝ} {hsym : J.Symmetric p} {hp : ∀ x, 0 ≤ p x} {h1 : ∑ x, p x = 1}
    {a s t : ℝ}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [MeasurableSpace S] 
    {Y : ℝ → Ω → ι → ℝ} {V : S → (ι → ℝ) → ι → ℝ}
    {g : Chain (JumpSystem.stationary hsym hp h1) μ X}
namespace Driven
variable [MeasurableSingletonClass S] [IsProbabilityMeasure μ] (h : Driven g Y V)
    {F : (ι → ℝ) → S → ℝ}

omit [MeasurableSingletonClass S] [IsProbabilityMeasure μ] [Fintype ι] [MeasurableSpace S] in
theorem quotient_limit (g : Chain (JumpSystem.stationary hsym hp h1) μ X)
    {w : Ω} {D : ℝ} (hd : HasDerivWithinAt (fun t => F (Y t w) (X 0 w)) D (Ici 0) 0) :
    Tendsto (fun t => quotient J F X Y t w) (𝓝[>] 0)
      (𝓝 (D+J.L (F (Y 0 w)) (X 0 w))) := by
  have h₁ := hasDerivWithinAt_iff_tendsto_slope.mp hd
  rw [Ici_diff_left] at h₁
  have h₂ := hasDerivWithinAt_iff_tendsto_slope.mp
    ((J.P_deriv (F (Y 0 w)) (X 0 w) 0).hasDerivWithinAt (s := Ici 0))
  rw [Ici_diff_left,J.P_zero_apply] at h₂
  obtain ⟨b,hb,he⟩ := (g.regular w).1 0
  apply (h₁.add h₂).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with t ht ht'
  have hX : X t w = X 0 w := he t (mem_Ioi.mp ht).le ht'
  simp only [slope_def_field,sub_zero,quotient,hX,J.P_zero_apply,add_div]

include h

omit [MeasurableSingletonClass S] [IsProbabilityMeasure μ] in
theorem quotient_bound (hf : ContDiff ℝ 1 F) :
    ∃ D : ℝ, ∀ t, 0 < t → ∀ w, ‖quotient J F X Y t w‖ ≤ D := by
  obtain ⟨L,_,hl⟩ := h.incr
  obtain ⟨C,_,hb⟩ := h.bounded
  obtain ⟨A,ha⟩ := h.test_bound hf.continuous
  obtain ⟨K,hk⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : ι → ℝ) C) (isCompact_closedBall _ _)
  refine ⟨K*L+‖J.L‖*A,fun t ht w => ?_⟩
  have hh (r : ℝ) : Y r w ∈ Metric.closedBall (0 : ι → ℝ) C := by
    rw [Metric.mem_closedBall,dist_zero_right]; exact hb r w
  have h₁ := hk.dist_le_mul _ (hh t) _ (hh 0)
  rw [dist_eq_norm,dist_eq_norm] at h₁
  have hu := (norm_le_pi_norm (F (Y t w)-F (Y 0 w)) (X t w)).trans
    (h₁.trans (mul_le_mul_of_nonneg_left (hl _ _ ht.le w) K.coe_nonneg))
  rw [Pi.sub_apply,sub_zero,← mul_assoc] at hu
  have h₂ := (semigroup_diff J (F (Y 0 w)) (X 0 w) ht.le).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha 0 w) (norm_nonneg _)) ht.le)
  rw [← Real.norm_eq_abs] at h₂
  rw [quotient,norm_div,Real.norm_eq_abs t,abs_of_pos ht,div_le_iff₀ ht,add_mul]
  exact (norm_add_le _ _).trans (add_le_add hu h₂)

theorem generator (hf : ContDiff ℝ 1 F) {D : Ω → ℝ}
    (hd : ∀ᵐ w ∂μ, HasDerivWithinAt (fun t => F (Y t w) (X 0 w)) (D w) (Ici 0) 0) :
    (∫ w, D w+J.L (F (Y 0 w)) (X 0 w) ∂μ) = 0 := by
  obtain ⟨A,ha⟩ := h.quotient_bound hf
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := quotient J F X Y) (f := fun w => D w+J.L (F (Y 0 w)) (X 0 w))
    (l := 𝓝[>] 0) (fun _ => A)
    (Eventually.of_forall fun t => (h.quotient_int hf.continuous t).aestronglyMeasurable)
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).mono fun t ht => ae_of_all _ (ha t ht)) (integrable_const _)
    (hd.mono fun _ hw => quotient_limit g hw)
  exact tendsto_nhds_unique ht (tendsto_nhds_of_eventually_eq
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).mono fun t ht => h.cancel hf.continuous (mem_Ioi.mp ht).le))

end Driven
end Kawasaki.JumpSystem
