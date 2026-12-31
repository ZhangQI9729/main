import Kawasaki.MartingaleLimit

/-! Time evaluation and integration of a continuous scalar
observable on càdlàg paths. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Kawasaki.DPath
open JumpSystem
variable {T : ℝ} {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (hT : 0 ≤ T)

def point (r : ℝ) : Window T := ⟨clipTime T r,clipTime_mem hT r⟩

theorem point_mono : Monotone (point hT) := fun _ _ h =>
  show min _ T ≤ min _ T from min_le_min (max_le_max le_rfl h) le_rfl

theorem point_cont : Continuous (point hT) :=
  ((continuous_const.max continuous_id).min continuous_const).subtype_mk _

theorem joint_eval : Measurable (fun y : DPath T E × ℝ => y.1 (point hT y.2)) := by
  let F (n : ℕ) (y : DPath T E × ℝ) := y.1 (point hT (roundTime n y.2))
  have hF (n : ℕ) : Measurable (F n) := by
    have hg : Measurable (fun y : DPath T E × ℤ => y.1 (point hT ((y.2:ℝ)/((n:ℝ)+1)))) :=
      measurable_from_prod_countable_left fun i =>
        eval_measurable (E := E) (point hT ((i:ℝ)/((n:ℝ)+1)))
    exact hg.comp (measurable_fst.prodMk (measurable_snd.mul_const ((n:ℝ)+1)).ceil)
  apply measurable_of_tendsto_metrizable hF
  rw [tendsto_pi_nhds]
  rintro ⟨f,t⟩
  have ht : Tendsto (fun n => roundTime n t) atTop (𝓝 t) := tendsto_order.mpr
    ⟨fun _ hr => Eventually.of_forall fun n => hr.trans_le (roundTime_ge n t),
     fun _ hr => roundTime_lt hr⟩
  exact (f.right (point hT t)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨((point_cont hT).tendsto t).comp ht,
      Eventually.of_forall fun n => point_mono hT (roundTime_ge n t)⟩)

def timeIntegral (g : E → ℝ) (t : ℝ) (f : DPath T E) :=
  ∫ r in (0:ℝ)..t, g (f (point hT r))

theorem measurable_integral {g : E → ℝ} (hg : Measurable g) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (timeIntegral hT g t) := by
  change Measurable (fun f => timeIntegral hT g t f)
  simp only [timeIntegral,intervalIntegral.integral_of_le ht]
  exact (hg.comp (joint_eval hT)).stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace E] [BorelSpace E] in
theorem observable_near {g : E → ℝ} (hg : Continuous g) {f : DPath T E} (hf : Continuous f.val)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in 𝓝 f, ∀ t, dist (g (f t)) (g (k t)) < ε := by
  have hu := (isCompact_range hf).uniformContinuousAt_of_continuousAt g
    (fun _ _ => hg.continuousAt) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ,hδ,he⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  obtain ⟨r,hr,h⟩ := j1_uniform hf hδ
  filter_upwards [Metric.ball_mem_nhds f hr] with k hk t
  exact he (a := (f t,k t)) ((dist_comm _ _).trans_lt (h k hk t)) (mem_range_self t)

theorem integral_continuousAt {g : E → ℝ} (hg : Continuous g) {t : ℝ} (ht : 0 ≤ t)
    {f : DPath T E} (hf : Continuous f.val) : ContinuousAt (timeIntegral hT g t) f := by
  obtain ⟨C,hC⟩ := (isCompact_range hf).exists_bound_of_continuousOn hg.continuousOn
  change Tendsto (fun k => timeIntegral hT g t k) (𝓝 f) (𝓝 (timeIntegral hT g t f))
  simp only [timeIntegral,intervalIntegral.integral_of_le ht]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1+C) _ _ (integrable_const _)
  · exact ae_of_all _ fun r => (hg.tendsto _).comp (eval_continuousAt hf (point hT r))
  · exact Eventually.of_forall fun k => (hg.measurable.comp
      ((joint_eval hT).comp (measurable_const (a := k) |>.prodMk measurable_id))).aestronglyMeasurable
  filter_upwards [observable_near hg hf zero_lt_one] with k hk
  apply ae_of_all
  intro r
  rw [← dist_zero_right]
  apply (dist_triangle _ (g (f (point hT r))) 0).trans
  rw [dist_zero_right]
  exact add_le_add ((dist_comm _ _).trans_le (hk _).le) (hC _ (mem_range_self _))

end Kawasaki.DPath
