import Kawasaki.EnergyDiskSampleControl

/-! Time-Lp convergence of the first sharp power at the critical stationary law, including order sixteen. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {T s t a d M ν A χ D C K : ℝ}
  {φ : ℕ → ℕ} {W : Type} [mW : MeasurableSpace W] {P : Measure W}
  {𝓕 : Filtration ℝ mW} {Y : FieldVersions H W} {U V : WickMap H}
variable {x y z : Phase} {w u : Noise T} {b c : ℝ → Phase} {L : ℝ}
variable {ht : 0 ≤ T} {m n l : ℕ} {F : WickMap H} {ψ : ℕ → ℕ} {ω : W}
  {B : RealMode → ℝ → W → ℝ} {Q : ℝ → Rough H} {X : Trajectory T}
attribute [local instance] factSixteen factEight

variable [IsProbabilityMeasure P]

theorem first_sharp_time (h : StationarySolution P Y M a d ν A χ U V)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : 0 < χ) :
    ∃ F : WickMap H, Wick.BothApproximations P Y (wickScale a d ν) 1 F := by
  let μ := P.map (Y.field zero_lt_one 0)
  haveI hμ : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (Y.measurable zero_lt_one 0).aemeasurable
  obtain ⟨Φ,hΦ,_⟩ := Wick.canonical_critical H M A ha hd hν hc
  have he : MeasurePreserving (coeff H (-1)) μ Φ.toMeasure := by
    refine ⟨(coeff_embedding _ _).measurable,?_⟩
    unfold μ
    rw [Measure.map_map (coeff_embedding _ _).measurable (Y.measurable _ _)]
    exact Reversal.critical_law h ha hd hν hc.ne' hΦ
  obtain ⟨_,hw⟩ := (Wick.canonical_wick hΦ ha hd hν hc he).2.2 1 (by decide)
  obtain ⟨F,hf,_,_⟩ := hw.2 (1/8) (by norm_num)
  have hr := Wick.stationary_radius (s := 1/8) h ha hd hν hc (m := 1) (by decide) (by norm_num) hf
  have hl := FieldVersions.marginal (h.reversible _ zero_lt_one)
  refine ⟨F,fun T q _ hq => ?_⟩
  have hu : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), P.map (fun w => Y.base (w,t)) = μ :=
    ae_of_all _ hl
  exact ⟨marginal_path_lp hq (Y.joint _) hu hf.meas hf.moments,fun b =>
    hr.time hf hl (Measure.AbsolutelyContinuous.refl P) b (volume.restrict (Ioc 0 T)) q hq⟩

omit [IsProbabilityMeasure P] in
theorem sharp_refine (h : Wick.BothApproximations P Y D m F) (T : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ ω ∂P, SharpLimit T D m p Y F (φ ∘ ψ) ω := by
  have he := ((h T p hp).2 true).comp
    (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  obtain ⟨ψ,hψ,hh⟩ := he.exists_seq_tendsto_ae
  exact ⟨ψ,hψ,hh⟩

end Kawasaki.Energy

