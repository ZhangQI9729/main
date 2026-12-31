import Kawasaki.SignedLaw

/-! Fourier equality for a difference of laws transfers to every bounded
Borel test. The resulting estimate is uniform over measurable sets. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
variable {ι Ω Ψ Δ E : Type} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ψ]
    [MeasurableSpace Δ] {P : Measure Ω} {Q : Measure Ψ} {R : Measure Δ}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {X : Ω → ι → ℝ} {Y : Ψ → ι → ℝ}
    {Z : Δ → ι → ℝ} {G : Δ → ℝ} {K : ℝ}

variable (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (hg : Measurable G) (hi : Integrable G R)
    (he : ∀ θ, cf Q Y θ - cf P X θ = moment R Z θ G)
include hx hy hz hg hi he

theorem signed_law : Q.map Y + positiveLaw R Z (-G) = P.map X + positiveLaw R Z G := by
  classical
  haveI := finiteLaw Z hi
  haveI := finiteLaw Z hi.neg
  apply Measure.ext_of_charFunDual
  funext L
  have hL : Measurable (wave (dualCoeff L)) := (wave_cont _).measurable
  have hw := (law_iff hx hy hz hg hi hL (fun x => (wave_norm _ _).le)).mpr
    (by simpa only [cf,moment,Complex.real_smul] using he (dualCoeff L))
  simpa only [wave,charWave,Chaos.form_apply,Chaos.lin,dualCoeff_apply,
    charFunDual_apply] using hw

theorem signed_test {f : (ι → ℝ) → ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ K) :
    (∫ y, f (Y y) ∂Q) - (∫ x, f (X x) ∂P) = ∫ z, G z * f (Z z) ∂R := by
  apply (law_iff hx hy hz hg hi hf hb).mp
  rw [signed_law hx hy hz hg hi he]

theorem signed_set {s : Set (ι → ℝ)} (hs : MeasurableSet s) :
    |(Q.map Y).real s - (P.map X).real s| ≤ ∫ z, |G z| ∂R := by
  let f : (ι → ℝ) → ℝ := s.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hs
  have hb (x) : ‖f x‖ ≤ 1 := by by_cases ha : x ∈ s <;> simp [f,ha]
  have h₁ (μ : Measure (ι → ℝ)) : (∫ x, f x ∂μ) = μ.real s := by
    simp [f,integral_indicator hs]
  rw [← h₁,← h₁,integral_map hy.aemeasurable hf.aestronglyMeasurable,
    integral_map hx.aemeasurable hf.aestronglyMeasurable,signed_test hx hy hz hg hi he hf hb]
  apply abs_integral_le_integral_abs.trans
  have hu : Integrable (fun z => G z * f (Z z)) R :=
    hi.smul_bdd 1 (hf.comp hz).aestronglyMeasurable (ae_of_all _ fun _ => hb _)
  apply integral_mono hu.abs hi.abs
  intro z
  simp only [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (by simpa using hb (Z z))

end Kawasaki.Reversal
