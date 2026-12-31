import Kawasaki.ReverseAverage
import Kawasaki.IncrementBracket

/-! Exact expectation of a terminal test times a martingale
coordinate, before taking the short-time limit. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
variable {W E ι : Type} [m : MeasurableSpace W] [MeasurableSpace E] [TopologicalSpace E]
    [BorelSpace E] [SecondCountableTopology E] {P : Measure W} [IsProbabilityMeasure P]
    {Y : ℝ → W → E} {b F x : E → ℝ} {t K : ℝ}
variable {𝓕 : Filtration ℝ m} {M L : ℝ → W → ℝ} {c d : ℝ}

structure Coordinate (P : Measure W) (𝓕 : Filtration ℝ m) (Y : ℝ → W → E) (x b : E → ℝ)
    (M : ℝ → W → ℝ) (c : ℝ) : Prop where
  motion : Motion P Y
  past : Measurable[𝓕 0] (Y 0)
  obs : Continuous x
  finite : Integrable x (P.map (Y 0))
  drift : Measurable b
  second : MemLp b 2 (P.map (Y 0))
  bracket : LinearBracket P 𝓕 1 M M c
  decomp : ∀ t ∈ Icc (0:ℝ) 1, M t =ᵐ[P] fluctuation Y x (integrated Y b) t

namespace Coordinate
variable (h : Coordinate P 𝓕 Y x b M c)
include h

omit [BorelSpace E] [SecondCountableTopology E] in
theorem drift_int : Integrable b (P.map (Y 0)) := h.second.integrable (by norm_num)

omit [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] in
theorem step (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᵐ w ∂P, M t w = x (Y t w) - x (Y 0 w) - t * average Y b t w := by
  filter_upwards [h.decomp _ ht] with w hw
  rw [average_eq]; exact hw

omit [BorelSpace E] [SecondCountableTopology E] in
theorem centered (ht : t ∈ Icc (0:ℝ) 1) (hF : Measurable F) (hK : ∀ x, ‖F x‖ ≤ K) :
    (∫ w, F (Y 0 w) * M t w ∂P) = 0 := by
  have hg := hF.comp h.past
  have hi := h.bracket.left.mart.inc_integrable (s := 0) le_rfl ht.1 ht.2
  have he := h.bracket.left.mart.weighted le_rfl ht.1 ht.2 hg
    (hi.bdd_mul (hg.mono (𝓕.le _) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun _ => hK _))
  simpa only [inc,h.bracket.left.zero,Pi.zero_apply,sub_zero] using he

omit [SecondCountableTopology E] in
theorem expand {s : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc (0:ℝ) 1)
    (hF : Measurable F) (hK : ∀ x, ‖F x‖ ≤ K) :
    (∫ w, F (Y s w) * M t w ∂P) =
      (∫ w, F (Y s w) * x (Y t w) ∂P) - (∫ w, F (Y s w) * x (Y 0 w) ∂P) -
        t * ∫ w, F (Y s w) * average Y b t w ∂P := by
  have hm := (hF.comp (h.motion.rev.meas _ hs)).aestronglyMeasurable (μ := P)
  have hb : ∀ᵐ w ∂P, ‖F (Y s w)‖ ≤ K := ae_of_all _ fun _ => hK _
  have hx (r) (hr : 0 ≤ r) : Integrable (fun w => F (Y s w) * x (Y r w)) P :=
    (((h.motion.at_time hr).integrable_comp h.obs.measurable.aestronglyMeasurable).mpr
      h.finite).bdd_mul hm hb
  have ha : Integrable (fun w => F (Y s w) * average Y b t w) P :=
    (h.motion.avg_integrable h.drift h.drift_int ht.1).1.integral_prod_left.bdd_mul hm hb
  rw [← integral_const_mul,← integral_sub' (hx _ ht.1) (hx _ le_rfl),
    ← integral_sub ((hx _ ht.1).sub (hx _ le_rfl)) (ha.const_mul t)]
  apply integral_congr_ae
  filter_upwards [h.step ht] with w hw
  simp only [hw,Pi.sub_apply]; ring

omit [SecondCountableTopology E] in
theorem endpoint (ht : t ∈ Icc (0:ℝ) 1) (hF : Continuous F) (hK : ∀ x, ‖F x‖ ≤ K) :
    (∫ w, F (Y t w) * M t w ∂P) =
      -2*t * ∫ w, F (Y 0 w) * average Y b t w ∂P := by
  have he := h.centered ht hF.measurable hK
  rw [h.expand le_rfl ht hF.measurable hK] at he
  have hm (r : ℝ) (hr : 0 ≤ r) := h.motion.expectation
    (hF.measurable.mul h.obs.measurable) hr
  rw [h.expand ht.1 ht hF.measurable hK,
      h.motion.avg_end hF hK h.drift h.drift_int ht.1,
      ← h.motion.exchange hF.measurable h.obs.measurable ht.1,
      (hm _ ht.1).trans (hm _ le_rfl).symm]
  linarith

omit [SecondCountableTopology E] in
theorem endpoint_limit (hF : Continuous F) (hK : ∀ x, ‖F x‖ ≤ K) :
    Tendsto (fun t => (∫ w, F (Y t w)*M t w ∂P) / t) (𝓝[>] 0)
      (𝓝 (-2 * ∫ u, F u * b u ∂P.map (Y 0))) := by
  refine ((h.motion.avg_limit hF hK h.drift h.drift_int).const_mul (-2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht ht'
  have ht0 : 0 < t := ht
  rw [h.endpoint ⟨ht0.le,le_of_lt ht'⟩ hF hK]
  field_simp

end Coordinate
end Kawasaki.Reversal
