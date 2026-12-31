import Kawasaki.LogShift

/-! A real L¹ equation for the Radon–Nikodym density at every
fixed shift size. All integrals on the right use the translated
score times the translated density. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Quadratic
variable {J Ω : Type} [DecidableEq J] {u : J → ℝ} {i : J} {s t a b v : ℝ}
    {F G : (J → ℝ) → ℝ}
variable {μ : Measure (J → ℝ)} [IsProbabilityMeasure μ]

def relative (μ : Measure (J → ℝ)) (u : J → ℝ) (x : J → ℝ) :=
  (μ.rnDeriv (product u) x).toReal

omit [DecidableEq J] [IsProbabilityMeasure μ] in
theorem relative_meas (μ : Measure (J → ℝ)) (u : J → ℝ) : Measurable (relative μ u) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

omit [DecidableEq J] in
theorem relative_integral (ha : μ ≪ product u) (F : (J → ℝ) → ℝ) :
    (∫ x, relative μ u x * F x ∂product u) = ∫ x, F x ∂μ :=
  integral_rnDeriv_smul ha

def meanPull (u : J → ℝ) (i : J) (F : (J → ℝ) → ℝ) (a : ℝ) (x : J → ℝ) :=
  ∫ t, pull u i F (t*a) x ∂unitTime

namespace LogDerivative
variable (h : LogDerivative μ i G) (ha : μ ≪ product u)
include h ha

omit [DecidableEq J] in
theorem source_int : Integrable (fun x => relative μ u x * G x) (product u) :=
  (integrable_rnDeriv_smul_iff ha).mpr h.int

variable (hu : 0 < u i)
include hu

theorem source_pairing (a : ℝ) (hf : Measurable F) (hb : ∀ x, ‖F x‖ ≤ b) :
    (∫ z, a * G z.1 * F (shift i (z.2*a) z.1) ∂μ.prod unitTime) =
      ∫ x, a * meanPull u i (fun x => relative μ u x * G x) a x * F x ∂product u := by
  let D (x : J → ℝ) := relative μ u x * G x
  have hm : Measurable D := (relative_meas _ _).mul h.meas
  have hj := pull_prod hu hm (h.source_int ha) a unitTime
  have h₁ : Integrable (fun z => a * G z.1 * F (shift i (z.2*a) z.1)) (μ.prod unitTime) :=
    ((h.int.const_mul a).comp_fst unitTime).smul_bdd _
      (hf.comp (move_meas i a)).aestronglyMeasurable (ae_of_all _ fun _ => hb _)
  have h₂ : Integrable (fun z => a * pull u i D (z.2*a) z.1 * F z.1)
      ((product u).prod unitTime) :=
    (hj.const_mul a).smul_bdd _ (hf.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun _ => hb _)
  rw [integral_prod_symm _ h₁]
  change _ = ∫ x, a * meanPull u i D a x * F x ∂product u
  have he : (∫ z, a * pull u i D (z.2*a) z.1 * F z.1 ∂(product u).prod unitTime) =
      ∫ x, a * meanPull u i D a x * F x ∂product u := by
    rw [integral_prod _ h₂]
    simp only [integral_mul_const,integral_const_mul,meanPull]
  rw [← he,integral_prod_symm _ h₂]
  apply integral_congr_ae
  filter_upwards with r
  simp only [mul_assoc,integral_const_mul]
  rw [pull_test hu hm hf,← relative_integral ha (fun x => G x * F (shift i (r*a) x))]
  simp only [D,mul_assoc]

theorem density_pairing (a : ℝ) (hf : Measurable F) (hb : ∀ x, ‖F x‖ ≤ b) :
    (∫ x, (pull u i (relative μ u) a x - relative μ u x) * F x ∂product u) =
      ∫ x, a * meanPull u i (fun x => relative μ u x * G x) a x * F x ∂product u := by
  have hi : Integrable (relative μ u) (product u) := Measure.integrable_toReal_rnDeriv
  have ht := pull_int hu (relative_meas _ _) hi a
  have hF (D : (J → ℝ) → ℝ) (hD : Integrable D (product u)) :
      Integrable (fun x => D x * F x) (product u) :=
    hD.smul_bdd b hf.aestronglyMeasurable (ae_of_all _ hb)
  simp only [sub_mul]
  rw [integral_sub (hF _ ht) (hF _ hi),pull_test hu (relative_meas _ _) hf a,
    relative_integral ha,relative_integral ha,h.translate_test a hf hb,h.source_pairing ha hu a hf hb]

theorem equation (a : ℝ) :
    ∀ᵐ x ∂product u, pull u i (relative μ u) a x - relative μ u x =
      a * meanPull u i (fun x => relative μ u x * G x) a x := by
  have hi : Integrable (relative μ u) (product u) := Measure.integrable_toReal_rnDeriv
  have ht := pull_int hu (relative_meas _ _) hi a
  have hs := pull_prod hu ((relative_meas _ _).mul h.meas) (h.source_int ha) a unitTime
  let D (x : J → ℝ) := pull u i (relative μ u) a x - relative μ u x
  let L (x : J → ℝ) := a * meanPull u i (fun x => relative μ u x * G x) a x
  apply Integrable.ae_eq_of_forall_setIntegral_eq D L (ht.sub hi)
    (hs.integral_prod_left.const_mul a)
  intro s hS _
  have he := h.density_pairing ha hu a (F := s.indicator (fun _ => 1))
    (measurable_const.indicator hS) (b := 1) (fun x => by by_cases hx : x ∈ s <;> simp [hx])
  change (∫ x, D x * s.indicator (fun _ => 1) x ∂product u) =
    ∫ x, L x * s.indicator (fun _ => 1) x ∂product u at he
  simpa only [← Set.indicator_mul_right s D (fun _ => 1),
    ← Set.indicator_mul_right s L (fun _ => 1),integral_indicator hS,mul_one] using he

end LogDerivative
end Kawasaki.Reversal
