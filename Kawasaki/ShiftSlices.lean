import Kawasaki.SliceODE

/-! Change of quantifiers in the shift identity. Only the endpoint
at the requested shift is required outside the time-a.e. statement. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Quadratic
variable {J Ω : Type} [DecidableEq J] {u : J → ℝ} {i : J} {s t a b v : ℝ}
    {F G : (J → ℝ) → ℝ}
variable {μ : Measure (J → ℝ)} [IsProbabilityMeasure μ]

theorem meanPull_joint (u : J → ℝ) (i : J) (hf : Measurable F) :
    Measurable (fun z : (J → ℝ) × ℝ => meanPull u i F z.2 z.1) := by
  have hm : Measurable (fun z : ((J → ℝ) × ℝ) × ℝ => pull u i F (z.2*z.1.2) z.1.1) :=
    (pull_joint u i hf).comp (show Measurable
      (fun z : ((J → ℝ) × ℝ) × ℝ => (z.1.1,z.2*z.1.2)) by fun_prop)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem meanPull_interval (u : J → ℝ) (i : J) (F : (J → ℝ) → ℝ)
    (x : J → ℝ) (a t : ℝ) :
    t*a * meanPull u i F (t*a) x =
      ∫ r in (0:ℝ)..t, a * pull u i F (r*a) x := by
  have he := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
    (fun r => pull u i F (r*a) x) t
  rw [zero_mul,one_mul,smul_eq_mul,
    intervalIntegral.integral_of_le zero_le_one] at he
  rw [intervalIntegral.integral_const_mul,← he]
  simp only [meanPull,unitTime,mul_assoc,mul_left_comm t a]

namespace LogDerivative
variable (h : LogDerivative μ i G) (ha : μ ≪ product u) (hu : 0 < u i)
include h ha hu

theorem equation_ae (a : ℝ) :
    ∀ᵐ x ∂product u, ∀ᵐ t ∂unitTime,
      pull u i (relative μ u) (t*a) x - relative μ u x =
        t*a * meanPull u i (fun y => relative μ u y * G y) (t*a) x := by
  have hm : Measurable (fun z : (J → ℝ) × ℝ => (z.1,z.2*a)) := by fun_prop
  have h₁ := ((pull_joint u i (relative_meas μ u)).comp hm).sub
    ((relative_meas μ u).comp measurable_fst)
  have h₂ := (measurable_snd.mul_const a).mul ((meanPull_joint u i
    ((relative_meas μ u).mul h.meas)).comp hm)
  refine (Measure.ae_ae_comm ?_).mpr (ae_of_all _ fun t => h.equation ha hu (t*a))
  exact measurableSet_eq_fun h₁ h₂

theorem slices (a : ℝ) :
    ∀ᵐ x ∂product u,
      let D := fun y => relative μ u y * G y
      let B := fun s => a * pull u i D (s*a) x
      Integrable B unitTime ∧
      (∀ᵐ t ∂unitTime, pull u i (relative μ u) (t*a) x =
        relative μ u x + ∫ s in (0:ℝ)..t, B s) ∧
      pull u i (relative μ u) (1*a) x = relative μ u x + ∫ s in (0:ℝ)..1, B s := by
  let D := fun y => relative μ u y * G y
  have hi := pull_prod hu ((relative_meas μ u).mul h.meas) (h.source_int ha) a unitTime
  filter_upwards [hi.prod_right_ae,h.equation_ae ha hu a,h.equation ha hu (1*a)]
    with x hx he he'
  refine ⟨hx.const_mul a,?_,?_⟩
  · filter_upwards [he] with t ht
    rw [← meanPull_interval,← ht]; ring
  rw [← meanPull_interval,← he']; ring

end LogDerivative
end Kawasaki.Reversal
