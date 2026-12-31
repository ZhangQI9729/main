import Kawasaki.ProductDensity

/-! Exact likelihood ratios and their powers on a finite projection.
Here u indexes positive reference variances. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Quadratic
variable {ι Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r v w p q C c : ℝ} {a d ν A M : ℝ}
variable {u : ι → ℝ} {S : Finset ι}

def product (u : ι → ℝ) : Measure (ι → ℝ) := Measure.infinitePi (fun i => law (u i))
instance product_prob (u : ι → ℝ) : IsProbabilityMeasure (product u) := by
  unfold product; infer_instance

def shifted (u : ι → ℝ) (r : ℝ) (i : ι) := u i/(1-r*u i)
def square (u : ι → ℝ) (S : Finset ι) (x : ι → ℝ) := ∑ i ∈ S, (x i^2-u i)
def normalizer (u : ι → ℝ) (r : ℝ) (S : Finset ι) := ∑ i ∈ S, correction (r*u i)
def likelihood (u : ι → ℝ) (r : ℝ) (S : Finset ι) (x : ι → ℝ) :=
  exp (r/2 * square u S x - normalizer u r S)

theorem likelihood_meas (u : ι → ℝ) (r : ℝ) (S : Finset ι) :
    Measurable (likelihood u r S) := by
  unfold likelihood square
  fun_prop

theorem likelihood_pos (u : ι → ℝ) (r : ℝ) (S : Finset ι) (x : ι → ℝ) :
    0 < likelihood u r S x := exp_pos _

theorem likelihood_prod (u : ι → ℝ) (r : ℝ) (S : Finset ι) (x : ι → ℝ) :
    ENNReal.ofReal (likelihood u r S x) = ∏ i ∈ S, ratio (u i) r (x i) := by
  rw [likelihood,square,normalizer,Finset.mul_sum,← Finset.sum_sub_distrib,exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (exp_pos _).le)]
  rfl

theorem finite_tilt (hu : ∀ i, 0 < u i) (hr : ∀ i, r*u i < 1) (S : Finset ι) :
    ((product u).withDensity (fun x => ENNReal.ofReal (likelihood u r S x))).map S.restrict =
      (product (shifted u r)).map S.restrict := by
  simp only [likelihood_prod]
  exact projection_density (μ := fun i => law (u i)) (η := fun i => law (shifted u r i))
    (fun i => ratio_meas (u i) r) (fun i => tilt (hu i) (hr i)) S

theorem likelihood_mass (hu : ∀ i, 0 < u i) (hr : ∀ i, r*u i < 1) (S : Finset ι) :
    ∫⁻ x, ENNReal.ofReal (likelihood u r S x) ∂product u = 1 := by
  have h := congrArg (fun μ : Measure (↥S → ℝ) => μ Set.univ) (finite_tilt hu hr S)
  simpa only [Measure.map_apply S.measurable_restrict MeasurableSet.univ,Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,measure_univ] using h

theorem likelihood_integrable (hu : ∀ i, 0 < u i) (hr : ∀ i, r*u i < 1) (S : Finset ι) :
    Integrable (likelihood u r S) (product u) := by
  refine ⟨(likelihood_meas _ _ _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (likelihood_pos u r S x).le)).mpr ?_⟩
  rw [likelihood_mass hu hr]
  exact ENNReal.one_lt_top

theorem likelihood_integral (hu : ∀ i, 0 < u i) (hr : ∀ i, r*u i < 1) (S : Finset ι) :
    ∫ x, likelihood u r S x ∂product u = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => (likelihood_pos u r S x).le)
      (likelihood_meas _ _ _).aestronglyMeasurable,likelihood_mass hu hr,ENNReal.toReal_one]

theorem likelihood_power (u : ι → ℝ) (r p : ℝ) (S : Finset ι) (x : ι → ℝ) :
    likelihood u r S x ^ p =
      exp (normalizer u (p*r) S - p*normalizer u r S) * likelihood u (p*r) S x := by
  rw [likelihood,likelihood,← exp_mul,← exp_add]
  congr 1
  ring

end Kawasaki.Quadratic
