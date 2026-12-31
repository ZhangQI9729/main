import Kawasaki.RotationCost

/-! A real integrable weight represents the difference of two laws.
Uniqueness is reduced to uniqueness of finite positive measures. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
variable {ι Ω Ψ Δ E : Type} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ψ]
    [MeasurableSpace Δ] {P : Measure Ω} {Q : Measure Ψ} {R : Measure Δ}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {X : Ω → ι → ℝ} {Y : Ψ → ι → ℝ}
    {Z : Δ → ι → ℝ} {G : Δ → ℝ} {K : ℝ}

def positiveLaw (R : Measure Δ) (Z : Δ → ι → ℝ) (G : Δ → ℝ) :=
  (R.withDensity (fun z => ENNReal.ofReal (G z))).map Z

omit [Fintype ι] in
theorem finiteLaw (Z : Δ → ι → ℝ) (hi : Integrable G R) :
    IsFiniteMeasure (positiveLaw R Z G) := by
  have he : ∫⁻ z, ENNReal.ofReal (G z) ∂R ≠ ∞ := by
    have h := (hasFiniteIntegral_iff_ofReal (μ := R)
      (Eventually.of_forall (fun z => le_max_right (G z) 0))).mp hi.pos_part.2
    simpa using h.ne
  letI := isFiniteMeasure_withDensity he
  exact Measure.isFiniteMeasure_map _ _

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : (ι → ℝ) → E}

omit [Fintype ι] in
theorem positive_integral (hz : Measurable Z) (hg : Measurable G) (hf : Measurable f) :
    (∫ x, f x ∂positiveLaw R Z G) = ∫ z, max (G z) 0 • f (Z z) ∂R := by
  rw [positiveLaw,integral_map hz.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal']

omit [Fintype ι] in
theorem difference_integral (hz : Measurable Z) (hg : Measurable G) (hi : Integrable G R)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ K) :
    (∫ x, f x ∂positiveLaw R Z G) - (∫ x, f x ∂positiveLaw R Z (-G)) =
      ∫ z, G z • f (Z z) ∂R := by
  have hm := (hf.comp hz).aestronglyMeasurable (μ := R)
  have hl : ∀ᵐ z ∂R, ‖(f ∘ Z) z‖ ≤ K := ae_of_all _ fun _ => hb _
  have ha : Integrable (fun z => max (G z) 0 • f (Z z)) R := hi.pos_part.smul_bdd _ hm hl
  have ha' : Integrable (fun z => max ((-G) z) 0 • f (Z z)) R := hi.neg.pos_part.smul_bdd _ hm hl
  rw [positive_integral hz hg hf,positive_integral (G := -G) hz hg.neg hf,← integral_sub ha ha']
  apply integral_congr_ae
  filter_upwards with z
  rw [← sub_smul,Pi.neg_apply,show max (G z) 0 - max (-G z) 0 = G z by
    grind]

omit [Fintype ι] in
theorem law_iff (hx : Measurable X) (hy : Measurable Y) (hz : Measurable Z)
    (hg : Measurable G) (hi : Integrable G R) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ K) :
    (∫ x, f x ∂(Q.map Y + positiveLaw R Z (-G))) = (∫ x, f x ∂(P.map X + positiveLaw R Z G)) ↔
      (∫ y, f (Y y) ∂Q) - (∫ x, f (X x) ∂P) = ∫ z, G z • f (Z z) ∂R := by
  haveI := finiteLaw Z hi
  haveI := finiteLaw Z hi.neg
  have hu (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ] : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable K (ae_of_all _ hb)
  rw [integral_add_measure (hu _) (hu _),integral_add_measure (hu _) (hu _),
    integral_map hx.aemeasurable hf.aestronglyMeasurable,
    integral_map hy.aemeasurable hf.aestronglyMeasurable,
    ← difference_integral hz hg hi hf hb]
  constructor <;> intro he <;> rw [← sub_eq_zero] at he ⊢ <;>
    convert he using 1 <;> abel

end Kawasaki.Reversal
