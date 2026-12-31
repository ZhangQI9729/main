import Kawasaki.DriftAverage

/-! Reversing either endpoint of the test against the integrated
drift. The short-time limit uses only continuity of the test. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
variable {W E ι : Type} [m : MeasurableSpace W] [MeasurableSpace E] [TopologicalSpace E]
    [BorelSpace E] [SecondCountableTopology E] {P : Measure W} [IsProbabilityMeasure P]
    {Y : ℝ → W → E} {b F x : E → ℝ} {t K : ℝ}

local instance : IsProbabilityMeasure unitTime :=
  ⟨by simp [unitTime,volume_Ioc]⟩

namespace Motion
variable (h : Motion P Y)
include h

omit [IsProbabilityMeasure P] [BorelSpace E] [SecondCountableTopology E] in
theorem end_exchange (hF : Measurable F) (hb : Measurable b) {s : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ w, F (Y t w) * b (Y s w) ∂P) = ∫ w, F (Y 0 w) * b (Y (t-s) w) ∂P := by
  let r (i : Bool) := if i then s else t
  have hr (i) : 0 ≤ r i := by cases i <;> simp [r,hs,hs.trans hst]
  have hr' (i) : 0 ≤ t - r i := by cases i <;> simp [r,hst]
  have he := h.rev.reverse t (hs.trans hst) Bool r hr hr'
  let G (u : Bool → E) := F (u false) * b (u true)
  have hg : Measurable G := (hF.comp (measurable_pi_apply _)).mul
    (hb.comp (measurable_pi_apply _))
  have hm := measurable_pi_lambda _ fun i => h.rev.meas _ (hr i)
  have hm' := measurable_pi_lambda _ fun i => h.rev.meas _ (hr' i)
  have he' := congrArg (fun μ : Measure (Bool → E) => ∫ u, G u ∂μ) he
  dsimp only at he'
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable,
    integral_map hm'.aemeasurable hg.aestronglyMeasurable] at he'
  simpa [G,r] using he'

omit [SecondCountableTopology E]
variable (hF : Continuous F) (hK : ∀ x, ‖F x‖ ≤ K) (hb : Measurable b)
    (hi : Integrable b (P.map (Y 0)))
include hF hK hb hi

theorem avg_test {s : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ w, F (Y s w) * average Y b t w ∂P) =
      ∫ r, ∫ w, F (Y s w) * b (Y (r*t) w) ∂P ∂unitTime := by
  have hu := (h.avg_integrable hb hi ht).1
  simp only [average,← integral_const_mul]
  apply integral_integral_swap
  exact hu.bdd_mul (hF.measurable.comp ((h.rev.meas _ hs).comp
    measurable_fst)).aestronglyMeasurable (ae_of_all _ fun _ => hK _)

theorem avg_end (ht : 0 ≤ t) :
    (∫ w, F (Y t w) * average Y b t w ∂P) =
      ∫ w, F (Y 0 w) * average Y b t w ∂P := by
  rw [h.avg_test hF hK hb hi ht ht,h.avg_test hF hK hb hi le_rfl ht]
  let g (r : ℝ) := ∫ w, F (Y 0 w) * b (Y (r*t) w) ∂P
  have he : (∫ r, g (1-r) ∂unitTime) = ∫ r, g r ∂unitTime := by
    have he' := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) g 1
    simpa only [sub_self,sub_zero,intervalIntegral.integral_of_le
      (zero_le_one : (0:ℝ) ≤ 1)] using he'
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [h.end_exchange hF.measurable hb (mul_nonneg hr.1.le ht)
    (mul_le_of_le_one_left ht hr.2)]
  simp only [g,sub_mul,one_mul]

theorem avg_limit :
    Tendsto (fun t => ∫ w, F (Y 0 w) * average Y b t w ∂P) (𝓝[>] 0)
      (𝓝 (∫ u, F u * b u ∂P.map (Y 0))) := by
  let g (t : ℝ) (z : W × ℝ) := F (Y (z.2*t) z.1) * b (Y 0 z.1)
  have hm (t) : Measurable (g t) :=
    (hF.measurable.comp (h.joint.comp (measurable_fst.prodMk (measurable_snd.mul_const t)))).mul
      (hb.comp ((h.rev.meas _ le_rfl).comp measurable_fst))
  have hb' := ((h.at_time le_rfl).integrable_comp hb.aestronglyMeasurable).mpr hi
  have hu := hb'.comp_fst unitTime
  have hj (t) : Integrable (g t) (P.prod unitTime) :=
    hu.bdd_mul (hF.measurable.comp (h.joint.comp
      (measurable_fst.prodMk (measurable_snd.mul_const t)))).aestronglyMeasurable
      (ae_of_all _ fun _ => hK _)
  have he (t : ℝ) (ht : 0 ≤ t) :
      (∫ z, g t z ∂P.prod unitTime) = ∫ w, F (Y 0 w) * average Y b t w ∂P := by
    rw [h.avg_test hF hK hb hi le_rfl ht,integral_prod_symm _ (hj t)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (h.exchange hF.measurable hb (mul_nonneg hr.1.le ht)).symm
  have he0 : (∫ z, g 0 z ∂P.prod unitTime) = ∫ u, F u * b u ∂P.map (Y 0) := by
    rw [integral_prod _ (hj 0)]
    simpa only [g,mul_zero,integral_const,probReal_univ,one_smul]
      using h.expectation (hF.measurable.mul hb) le_rfl
  rw [← he0]
  refine Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := g) (fun z => K * ‖b (Y 0 z.1)‖)
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ fun z => by
      dsimp only [g]; rw [norm_mul]; gcongr; exact hK _) (hu.norm.const_mul K) ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact he t (le_of_lt ht)
  exact ae_of_all _ fun z => tendsto_nhdsWithin_of_tendsto_nhds
    (((hF.comp ((h.paths z.1).comp (continuous_const.mul continuous_id))).mul
      continuous_const).continuousAt)

end Motion
end Kawasaki.Reversal
