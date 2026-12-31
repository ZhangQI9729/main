import Kawasaki.CubicLimit

/-! The logarithmic derivative identity under the law of all modes
follows from reversibility and the cubic cutoff limit. -/
open MeasureTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open RealMode
variable {W : Type} [m : MeasurableSpace W] {P : Measure W} [IsProbabilityMeasure P]
    {a d ν A χ M D s K : ℝ} {N : Probe → ℝ → W → ℝ}
    {ρ : Plane → ℝ} {H : Cutoff ρ} {Y : FieldVersions H W} {U V : WickMap H}

open Wick Quadratic
variable {E : Spectrum → ℝ} {φ : ℕ → ℕ}
variable (h : StationarySolution P Y M a d ν A χ U V)
    (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hc : χ ≠ 0)


include h ha hd
open Complex (I)

omit ha hd in
theorem score_int (i : RealMode) :
    Integrable (score V a d ν A χ i) (P.map (Y.field zero_lt_one 0)) := by
  haveI := Measure.isProbabilityMeasure_map (Y.measurable zero_lt_one 0).aemeasurable (μ := P)
  exact ((coord_lp h i).integrable.div_const _).add (correction_lp h i).2.integrable

theorem score_identity (S : Finset RealMode) (i : S) (θ : S → ℝ) :
    moment (P.map (Y.field zero_lt_one 0)) (S.restrict ∘ coordinates H (-1)) θ
      (score V a d ν A χ i.val) = (θ i:ℂ)*I*
        cf (P.map (Y.field zero_lt_one 0)) (S.restrict ∘ coordinates H (-1)) θ := by
  haveI := Measure.isProbabilityMeasure_map (Y.measurable zero_lt_one 0).aemeasurable (μ := P)
  let j : S → RealMode := Subtype.val
  have hj : Function.Injective j := Subtype.val_injective
  have hx : Measurable (fun z => coordinates H (-1) z ∘ j) :=
    measurable_pi_lambda _ fun i => ((probe (j i)).view_cont _ _).measurable
  apply trig_identity hx (score_int h (j i)) (i := i)
  · have he := reversal_ibp h ha hd j (j i) (cos_test θ)
    simp only [trig_derivative hasDerivAt_cos θ _ hj] at he
    exact he
  have he := reversal_ibp h ha hd j (j i) (sin_test θ)
  simp only [trig_derivative hasDerivAt_sin θ _ hj] at he
  exact he

include hν hc
theorem field_log (hφ : StrictMono φ) (i : RealMode)
    (hv : Measurable (potentialModes M a d ν A χ E))
    (hl : ∀ᵐ x ∂product (weight (wickScale a d ν)),
      Tendsto (fun n => cutPotential M a d ν A χ (φ n) x) atTop
        (𝓝 (potentialModes M a d ν A χ E x))) :
    LogDerivative ((P.map (Y.field zero_lt_one 0)).map (coordinates H (-1))) i
      (grad (weight (wickScale a d ν)) i (potentialModes M a d ν A χ E)) := by
  have hm := grad_meas hv (weight (wickScale a d ν)) i
  have hx := (coordinates_cont H (-1)).measurable
  have he := grad_score h ha hd hν hc hφ i hl
  refine ⟨hm,(integrable_map_measure hm.aestronglyMeasurable hx.aemeasurable).mpr
    ((score_int h i).congr (he.mono fun _ hz => hz.symm)),?_⟩
  intro S hi θ
  have hw : Measurable (fun z : Modes => wave θ (S.restrict z)) :=
    (wave_cont θ).measurable.comp (S.measurable_restrict (X := fun _ => ℝ))
  have hg : Measurable (fun z : Modes =>
      (grad (weight (wickScale a d ν)) i (potentialModes M a d ν A χ E) z : ℂ) *
        wave θ (S.restrict z)) := (Complex.continuous_ofReal.measurable.comp hm).mul hw
  rw [moment,integral_map hx.aemeasurable hg.aestronglyMeasurable,
    cf,integral_map hx.aemeasurable hw.aestronglyMeasurable]
  refine Eq.trans (integral_congr_ae ?_) (score_identity h ha hd S ⟨i,hi⟩ θ)
  filter_upwards [he] with z hz
  rw [hz]
  rfl

end Kawasaki.Reversal

