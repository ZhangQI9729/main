import Kawasaki.EnergyPulseFinite

/-! From finite-dimensional weighted identities to full laws and absolute continuity. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal
noncomputable section
namespace Kawasaki.Energy
open RealMode
variable {T σ t s a b r : ℝ} {p q : Phase} {W : Type} [mW : MeasurableSpace W]
  {P : Measure W} {𝓕 : Filtration ℝ mW} {B : RealMode → ℝ → W → ℝ}
variable {D E : Type} [MeasurableSpace D] [MeasurableSpace E]
    {X Y : W → D} {L : W → ℝ≥0∞} {Z : W → E} {ν : Measure E}

theorem Weighted.law (h : Weighted P X Y L) (hx : Measurable X) (hy : Measurable Y)
    (hl : Measurable L) : (P.withDensity L).map Y = P.map X := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hy,lintegral_map hf hx]
  exact (lintegral_withDensity_eq_lintegral_mul P hl (hf.comp hy)).trans (h _ hf)

theorem weighted_of_law (h : (P.withDensity L).map Y = P.map X)
    (hx : Measurable X) (hy : Measurable Y) (hl : Measurable L) : Weighted P X Y L := by
  intro f hf
  have he := congrArg (fun m => ∫⁻ x, f x ∂m) h
  simp only [lintegral_map hf hx,lintegral_map hf hy] at he
  exact (lintegral_withDensity_eq_lintegral_mul P hl (hf.comp hy)).symm.trans he

theorem Weighted.ac (h : Weighted P X Y L) (hx : Measurable X) (hy : Measurable Y)
    (hl : Measurable L) (hp : ∀ w, L w ≠ 0) : P.map Y ≪ P.map X := by
  rw [← h.law hx hy hl]
  exact (withDensity_absolutelyContinuous' hl.aemeasurable (ae_of_all _ hp)).map hy

theorem Weighted.congr {X' Y' : W → D} {L' : W → ℝ≥0∞} (h : Weighted P X Y L)
    (hx : X =ᵐ[P] X') (hy : Y =ᵐ[P] Y') (hl : L =ᵐ[P] L') : Weighted P X' Y' L' := by
  intro f hf
  refine Eq.trans (lintegral_congr_ae ?_) ((h _ hf).trans
    (lintegral_congr_ae (hx.mono fun _ e => congrArg f e)))
  filter_upwards [hy,hl] with w hw hu
  rw [hw,hu]

theorem weighted_path [IsFiniteMeasure P] {J : Type}
    {A : D → J → E} (ha : MeasurableEmbedding A)
    (hx : Measurable X) (hy : Measurable Y) (hl : Measurable L)
    (h : ∀ S : Finset J, Weighted P (S.restrict ∘ A ∘ X) (S.restrict ∘ A ∘ Y) L) :
    Weighted P X Y L := by
  refine weighted_of_law (ha.map_injective ?_) hx hy hl
  symm
  apply pi_law_ext
  intro S
  rw [Measure.map_map ha.measurable hx,Measure.map_map ha.measurable hy,
    Measure.map_map S.measurable_restrict (ha.measurable.comp hx),
    Measure.map_map S.measurable_restrict (ha.measurable.comp hy)]
  exact ((h S).law (S.measurable_restrict.comp (ha.measurable.comp hx))
    (S.measurable_restrict.comp (ha.measurable.comp hy)) hl).symm

end Kawasaki.Energy

