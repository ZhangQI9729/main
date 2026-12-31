import Kawasaki.UniformPast

/-! Right continuity, left limits and pointwise measurability for uniform truncation limits. -/
open MeasureTheory Filter Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    {M : ℝ → Ω → ℝ} {U : ℝ → ℝ → Ω → ℝ} {w : Ω} {t a T C : ℝ}
variable {F G : ℝ → Ω → ℝ} {X Y : ℝ → ℝ → Ω → ℝ} {q : ℝ}

namespace UniformPast

theorem time (h : UniformPast μ T X F) (hm : ∀ a t, AEStronglyMeasurable (X a t) μ)
    (ht : t ≤ T) : AEStronglyMeasurable (F t) μ :=
  aestronglyMeasurable_of_tendsto_ae atBot (fun a => hm a t)
    (h.uniform.mono fun _ hw => hw.tendsto_at ht)

theorem right (h : UniformPast μ T X F)
    (hr : ∀ a t w, ContinuousWithinAt (fun r => X a r w) (Set.Ici t) t) :
    ∀ᵐ w ∂μ, ∀ t < T, ContinuousWithinAt (fun r => F r w) (Set.Ici t) t := by
  filter_upwards [h.uniform] with w hw t ht
  have hlo : 𝓝[≥] t ≤ 𝓟 (Set.Iic T) := le_principal_iff.mpr
    (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ht))
  exact (hw.tendstoUniformlyOnFilter.mono_right hlo).tendsto_of_eventually_tendsto
    (Eventually.of_forall fun a => (hr a t w).tendsto) (hw.tendsto_at ht.le)

theorem left (h : UniformPast μ T X F)
    (hl : ∀ a t w, ∃ z, Tendsto (fun r => X a r w) (𝓝[<] t) (𝓝 z)) :
    ∀ᵐ w ∂μ, ∀ t ≤ T, ∃ z, Tendsto (fun r => F r w) (𝓝[<] t) (𝓝 z) := by
  filter_upwards [h.uniform] with w hw t ht
  apply cauchy_iff_exists_le_nhds.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨a,ha⟩ := (Metric.tendstoUniformlyOn_iff.mp hw _ hε').exists
  obtain ⟨z,hz⟩ := hl a t w
  have he : ∀ᶠ r in 𝓝[<] t, dist (F r w) z < ε/2 := by
    filter_upwards [hz.eventually (Metric.ball_mem_nhds z hε'),self_mem_nhdsWithin] with r hr hrt
    have h₁ := ha r ((Set.mem_Iio.mp hrt).le.trans ht)
    have h₂ := Metric.mem_ball.mp hr
    exact (dist_triangle _ (X a r w) _).trans_lt (by linarith)
  refine ⟨Metric.ball z (ε/2),he,fun x hx y hy => ?_⟩
  have hy' := Metric.mem_ball.mp hy
  rw [dist_comm y z] at hy'
  exact (dist_triangle x z y).trans_lt (by linarith [Metric.mem_ball.mp hx])

end UniformPast

end Kawasaki

