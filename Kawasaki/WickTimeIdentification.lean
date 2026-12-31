import Kawasaki.WickTimeIncrements

/-! The first path limit recovers all input modes at all times. At each deterministic time every degree agrees with the static Borel version. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Wick
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T M D s : ℝ} {p m r L : ℕ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → C(Window T,Spectrum)}
omit [IsProbabilityMeasure P]
variable {F : Ω → C(Window T,Little H (-s))} {μ : Measure (Little H (-1))}
    {X : Spectrum → Little H (-1)} {U : Little H (-1) → Spectrum}

theorem PathWick.first (h : PathWick P H s D 1 Z F) :
    ∀ᵐ w ∂P, ∀ t, coeff H (-s) (F w t) = Z w t := by
  obtain ⟨u,hu,hh⟩ := (h.probability false).exists_seq_tendsto_ae
  filter_upwards [hh] with w hw
  intro t
  have he := ((continuous_eval_const t).tendsto (F w)).comp hw
  exact tendsto_nhds_unique (((continuous_pi (coeff_cont H (-s))).tendsto (F w t)).comp he)
    ((Chaos.first_limit H (-s) D false (Z w t)).comp hu.tendsto_atTop)

theorem ReferenceVersion.inverse (h : ReferenceVersion H 1 M D X)
    (hc : MeasurePreserving (coeff H (-1)) μ (reference M D)) :
    MeasurePreserving X (reference M D) μ := by
  refine ⟨h.meas,(coeff_embedding H (-1)).map_injective ?_⟩
  rw [Measure.map_map (coeff_embedding _ _).measurable h.meas,hc.map_eq,
    Measure.map_congr (show (coeff H (-1) ∘ X) =ᵐ[reference M D] id from h.agrees),Measure.map_id]

theorem PathWick.fixed (h : PathWick P H s D m Z F) (hz : Marginals P Z M D) (hs : 0 < s)
    (hx : ReferenceVersion H 1 M D X) (hc : MeasurePreserving (coeff H (-1)) μ (reference M D))
    (hu : GaussianWick μ D m U) (t : Window T) :
    ∀ᵐ w ∂P, coeff H (-s) (F w t) = U (X (Z w t)) := by
  obtain ⟨W,hW,he,_⟩ := hu.2 s hs
  obtain ⟨u,hu,hh⟩ := (h.probability false).exists_seq_tendsto_ae
  obtain ⟨v,hv,hh'⟩ := (hW.prob.comp hu.tendsto_atTop).exists_seq_tendsto_ae
  have hx' := (hx.inverse hc).comp (hz t)
  filter_upwards [hh,(hz t).quasiMeasurePreserving.ae hx.agrees,
    hx'.quasiMeasurePreserving.ae hh'] with w hw hw' hw''
  have he' := ((continuous_eval_const t).tendsto (F w)).comp (hw.comp hv.tendsto_atTop)
  have ha : Tendsto (fun n => Chaos.power H (-s) D m false (u (v n)) (Z w t))
      atTop (𝓝 (F w t)) := he'
  have hb : Tendsto (fun n => wickField H (-1) (-s) D m (u (v n)) (X (Z w t)))
      atTop (𝓝 (W (X (Z w t)))) := hw''
  simp only [← Chaos.smooth_power,hw'] at hb
  rw [tendsto_nhds_unique ha hb,he]

end Kawasaki.Wick

