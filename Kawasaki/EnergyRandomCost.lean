import Kawasaki.EnergyRandomPulse

/-! Accumulation of the adaptive likelihood and its quadratic cost. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}
variable {l h u : Window T} {Q : Measure (Noise T)} {w v : Noise T}
    {D E : Type} {F : Noise T → D} {G : Noise T → E} {R K : ℝ}
namespace Decision
variable (d : Decision Q l R)

theorem append (hQ : Wiener T σ Q) (hσ : 0 < σ) (hl : l ≤ h)
    {U : Noise T → Noise T} {L : Noise T → ℝ≥0∞}
    (hu : Measurable U) (hm : Measurable L) (hu' : Past Q l U) (hm' : Past Q l L)
    (he : Weighted Q id (fun w => w + U w) L) :
    Weighted Q id (fun w => w + (U w + d.drift h w)) (fun w => L w * d.likelihood σ h w) := by
  intro f hf
  have ha := d.translate hQ hσ hl _ (hm.mul (hf.comp (measurable_id.add hu)))
  refine Eq.trans (lintegral_congr_ae ?_) (ha.trans (he f hf))
  filter_upwards [d.preserve hl hu',d.preserve hl hm'] with w hw hm
  simp only [id_eq,Function.comp_apply,hw,hm]
  rw [add_comm (U w),add_assoc (a := w)]
  ring

theorem renormalize (hQ : Wiener T σ Q) (hσ : 0 < σ) (hl : l ≤ h)
    {L : Noise T → ℝ≥0∞} (hm : Measurable L) (hm' : Past Q l L) :
    (∫⁻ w, L w * d.likelihood σ h w ∂Q) = ∫⁻ w, L w ∂Q := by
  refine Eq.trans (lintegral_congr_ae ?_) (d.translate hQ hσ hl L hm)
  filter_upwards [d.preserve hl hm'] with w hw
  rw [hw,mul_comm]

theorem cost (hQ : Wiener T σ Q) (hσ : 0 < σ) (hl : l ≤ h)
    {L : Noise T → ℝ≥0∞} (hm : Measurable L) (hm' : Past Q l L) :
    (∫⁻ w, (L w * d.likelihood σ h w)^2 ∂Q) ≤
      ENNReal.ofReal (exp ((h.val-l.val)*R^2/σ)) * ∫⁻ w, (L w)^2 ∂Q := by
  have hh : Past Q l (fun w => (L w)^2) := hm'.comp (fun x => x^2)
  rw [← d.twice.renormalize hQ hσ hl (hm.pow_const 2) hh,
    ← lintegral_const_mul _ ((hm.pow_const 2).mul (d.twice.likelihood_meas _ _))]
  apply lintegral_mono
  intro w
  dsimp only
  rw [mul_pow,d.squared,mul_left_comm]
  have hd : ‖d.value w‖ ≤ R := d.bound _
  have ht : 0 ≤ h.val-l.val := sub_nonneg.mpr hl
  gcongr

end Decision

end Kawasaki.Energy

