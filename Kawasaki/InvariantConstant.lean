import Kawasaki.Resample

/-! A bounded one-to-one transform reduces constancy to the
uniqueness of a probability measure fixed by coordinate resampling. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Quadratic
variable {J Ω : Type} [DecidableEq J] {u : J → ℝ} {i : J} {s t a b v : ℝ}
    {F G : (J → ℝ) → ℝ}
variable {μ : Measure (J → ℝ)} [IsProbabilityMeasure μ]


theorem density_one {W : (J → ℝ) → ℝ≥0∞} (hm : Measurable W)
    [IsProbabilityMeasure ((product u).withDensity W)]
    (he : ∀ i, ∀ᵐ z ∂(product u).prod (law (u i)), W (replaceAt i z) = W z.1) :
    ∀ᵐ x ∂product u, W x = 1 := by
  suffices (product u).withDensity W = product u by
    exact (withDensity_eq_iff_of_sigmaFinite hm.aemeasurable
      (measurable_const (a := 1)).aemeasurable).mp (this.trans withDensity_one.symm)
  apply resample_unique
  intro i
  have hh : W ∘ replaceAt i =ᵐ[(product u).prod (law (u i))] (fun z => W z.1) := he i
  rw [prod_withDensity_left hm,← withDensity_congr_ae hh,
    map_density _ (replace_meas i) hm,replace_product]

theorem invariant_constant (hu : ∀ i, 0 < u i) (hf : Measurable F) (hp : ∀ x, 0 ≤ F x)
    (he : ∀ i t, ∀ᵐ x ∂product u, F (shift i t x) = F x) :
    ∃ c, ∀ᵐ x ∂product u, F x = c := by
  let z := ∫ x, exp (-F x) ∂product u
  have hi : Integrable (fun x => exp (-F x)) (product u) := by
    refine (integrable_const (1 : ℝ)).mono' hf.neg.exp.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (hp x))
  have hz : 0 < z := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) hi).mpr
    simp [Function.support,exp_ne_zero]
  let W := fun x => ENNReal.ofReal (exp (-F x)/z)
  have hm : Measurable W := (hf.neg.exp.div_const z).ennreal_ofReal
  haveI : IsProbabilityMeasure ((product u).withDensity W) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    unfold W
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const z)
        (Eventually.of_forall fun x => (div_pos (exp_pos _) hz).le),
      integral_div,show (∫ x, exp (-F x) ∂product u) = z from rfl,div_self hz.ne',
      ENNReal.ofReal_one]
  have hh := density_one (u := u) hm fun i => by
    filter_upwards [replace_ae (hu i) hf (he i)] with x hx
    simp only [W,hx]
  refine ⟨-log z,?_⟩
  filter_upwards [hh] with x hx
  have heq : exp (-F x) = z := (div_eq_one_iff_eq hz.ne').mp (ENNReal.ofReal_eq_one.mp hx)
  rw [← heq,log_exp,neg_neg]

variable {V : (J → ℝ) → ℝ} {Z : ℝ}

theorem identify (ha : μ ≪ product u) (hu : ∀ i, 0 < u i) (hv : Measurable V)
    (hz : 0 < Z) (hm : ∫ x, exp (V x) ∂product u = Z)
    (h : ∀ i, ∃ G p c, LogDerivative μ i G ∧ Along u i V G p c) :
    (product u).withDensity (fun x => ENNReal.ofReal (exp (V x) / Z)) = μ := by
  have he (i : J) (t : ℝ) :
      ∀ᵐ x ∂product u, quotient μ u V (shift i t x) = quotient μ u V x := by
    obtain ⟨G,p,c,hG,hp⟩ := h i
    exact hp.invariant hG ha (hu i) t
  obtain ⟨k,hk⟩ := invariant_constant hu (quotient_meas μ u hv)
    (fun x => mul_nonneg ENNReal.toReal_nonneg (exp_pos _).le) he
  have hd : relative μ u =ᵐ[product u] (fun x => k * exp (V x)) := by
    filter_upwards [hk] with x hx
    rw [← hx,quotient,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]
  have hi := relative_integral ha (fun _ => 1)
  simp only [mul_one,integral_const,probReal_univ,one_smul] at hi
  rw [integral_congr_ae hd,integral_const_mul,hm] at hi
  have hZ : k = 1/Z := (eq_div_iff hz.ne').mpr hi
  refine Eq.trans (withDensity_congr_ae ?_) (Measure.withDensity_rnDeriv_eq _ _ ha)
  filter_upwards [hd,Measure.rnDeriv_lt_top μ (product u)] with x hx ht
  change relative μ u x = k * exp (V x) at hx
  rw [hZ,div_mul_eq_mul_div,one_mul] at hx
  rw [← hx,relative,ENNReal.ofReal_toReal ht.ne]

end Kawasaki.Reversal

