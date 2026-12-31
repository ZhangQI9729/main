import Kawasaki.FieldSolution
import Kawasaki.PeakL1

/-! §7, p:reversal-ibp. Rescale the short time integral to the unit
interval. The drift is only measurable on the state space. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
variable {W E ι : Type} [m : MeasurableSpace W] [MeasurableSpace E] [TopologicalSpace E]
    [BorelSpace E] [SecondCountableTopology E] {P : Measure W} [IsProbabilityMeasure P]
    {Y : ℝ → W → E} {b F x : E → ℝ} {t K : ℝ}

abbrev unitTime := volume.restrict (Ioc (0:ℝ) 1)

local instance : IsProbabilityMeasure unitTime :=
  ⟨by simp [unitTime,volume_Ioc]⟩

def average (Y : ℝ → W → E) (b : E → ℝ) (t : ℝ) (w : W) :=
  ∫ r, b (Y (r*t) w) ∂unitTime

omit [MeasurableSpace W] [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
    [SecondCountableTopology E] in
theorem average_eq (Y : ℝ → W → E) (b : E → ℝ) (t : ℝ) (w : W) :
    t * average Y b t w = integrated Y b t w := by
  simpa only [average,unitTime,intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1),
    smul_eq_mul,zero_mul,one_mul,integrated] using
    intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
      (fun s => b (Y s w)) t

structure Motion (P : Measure W) (Y : ℝ → W → E) : Prop where
  rev : ReversibleLaw P Y
  paths : ∀ w, Continuous (fun t => Y t w)
  joint : Measurable (fun z : W × ℝ => Y z.2 z.1)

namespace Motion
variable (h : Motion P Y)
include h

omit [IsProbabilityMeasure P] [BorelSpace E] [SecondCountableTopology E] in
theorem at_time (ht : 0 ≤ t) : MeasurePreserving (Y t) P (P.map (Y 0)) :=
  ⟨h.rev.meas t ht,h.rev.marginal t ht⟩

omit [IsProbabilityMeasure P] [BorelSpace E] [SecondCountableTopology E] in
theorem expectation (hb : Measurable b) (ht : 0 ≤ t) :
    (∫ w, b (Y t w) ∂P) = ∫ u, b u ∂P.map (Y 0) := by
  rw [← h.rev.marginal t ht,integral_map (h.rev.meas t ht).aemeasurable hb.aestronglyMeasurable]

omit [IsProbabilityMeasure P] [BorelSpace E] [SecondCountableTopology E] in
theorem exchange (hF : Measurable F) (hb : Measurable b) (ht : 0 ≤ t) :
    (∫ w, F (Y 0 w) * b (Y t w) ∂P) = ∫ w, F (Y t w) * b (Y 0 w) ∂P := by
  let r (i : Bool) := if i then t else 0
  have hr (i) : 0 ≤ r i := by cases i <;> simp [r,ht]
  have hr' (i) : 0 ≤ t - r i := by cases i <;> simp [r,ht]
  have he := h.rev.reverse t ht Bool r hr hr'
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

omit [BorelSpace E] [SecondCountableTopology E] in
theorem avg_integrable (hb : Measurable b) (hi : Integrable b (P.map (Y 0))) (ht : 0 ≤ t) :
    Integrable (fun z : W × ℝ => b (Y (z.2*t) z.1)) (P.prod unitTime) ∧
      (∫ w, average Y b t w ∂P) = ∫ u, b u ∂P.map (Y 0) := by
  have hx : Measurable (fun z : W × ℝ => Y (z.2*t) z.1) :=
    h.joint.comp (measurable_fst.prodMk (measurable_snd.mul_const t))
  have hs : ∀ᵐ r ∂unitTime, P.map (Y (r*t)) = P.map (Y 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact h.rev.marginal _ (mul_nonneg hr.1.le ht)
  simpa only [probReal_univ,one_mul,average] using
    marginal_integral (τ := unitTime) hx hs hb hi

omit [BorelSpace E] [SecondCountableTopology E] in
theorem avg_second (hb : Measurable b) (hi : MemLp b 2 (P.map (Y 0))) (ht : 0 ≤ t) :
    MemLp (average Y b t) 2 P ∧
      (∫ w, average Y b t w ^ 2 ∂P) ≤ ∫ u, b u ^ 2 ∂P.map (Y 0) := by
  have h₁ := (h.avg_integrable hb (hi.integrable (by norm_num)) ht).1
  obtain ⟨h₂,he⟩ := h.avg_integrable (hb.pow_const (2:ℕ)) hi.integrable_sq ht
  have hm : AEStronglyMeasurable (average Y b t) P := h₁.integral_prod_left.aestronglyMeasurable
  have hn : ∀ᵐ w ∂P, average Y b t w ^ 2 ≤ average Y (fun x => b x ^ 2) t w := by
    filter_upwards [h₁.prod_right_ae,h₂.prod_right_ae] with w hw hw'
    exact mean_sq_bound hw hw'
  have hj := h₂.integral_prod_left
  have hg : Integrable (fun w => average Y b t w ^ 2) P :=
    hj.mono' ((hm.aemeasurable.pow_const _).aestronglyMeasurable) (by
      filter_upwards [hn] with w hw
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hw)
  exact ⟨(memLp_two_iff_integrable_sq hm).mpr hg,(integral_mono_ae hg hj hn).trans_eq he⟩

end Motion
end Kawasaki.Reversal
