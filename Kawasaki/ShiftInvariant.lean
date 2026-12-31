import Kawasaki.ShiftSlices

/-! The integrating factor for the full one-dimensional density
contains the Gaussian quadratic. It cancels the Gaussian translation
factor and leaves invariance of the quotient by the Gibbs weight. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Quadratic
variable {J Ω : Type} [DecidableEq J] {u : J → ℝ} {i : J} {s t a b v : ℝ}
    {F G : (J → ℝ) → ℝ}
variable {μ : Measure (J → ℝ)} [IsProbabilityMeasure μ]

variable {V : (J → ℝ) → ℝ} {p c : (J → ℝ) → ℝ → ℝ}

structure Along (u : J → ℝ) (i : J) (V G : (J → ℝ) → ℝ)
    (p c : (J → ℝ) → ℝ → ℝ) : Prop where
  cont : ∀ x, Continuous (c x)
  joint : Measurable (fun z : (J → ℝ) × ℝ => c z.1 z.2)
  deriv : ∀ x t, HasDerivAt (p x) (c x t) t
  value : ∀ t, ∀ᵐ x ∂product u,
    p x t = V (shift i t x) - (x i + t)^2/(2*u i)
  slope : ∀ t, ∀ᵐ x ∂product u, c x t = -G (shift i t x)

def quotient (μ : Measure (J → ℝ)) (u : J → ℝ) (V : (J → ℝ) → ℝ) (x : J → ℝ) :=
  relative μ u x * exp (-V x)

omit [DecidableEq J] [IsProbabilityMeasure μ] in
theorem quotient_meas (μ : Measure (J → ℝ)) (u : J → ℝ) (hv : Measurable V) :
    Measurable (quotient μ u V) := (relative_meas _ _).mul hv.neg.exp

namespace Along
variable (e : Along u i V G p c)
include e

theorem almost (hg : Measurable G) (a : ℝ) :
    ∀ᵐ x ∂product u, ∀ᵐ t ∂unitTime, c x (-(t*a)) = -G (shift i (-(t*a)) x) := by
  have hm : Measurable (fun z : (J → ℝ) × ℝ => (z.1,-(z.2*a))) := by fun_prop
  refine (Measure.ae_ae_comm ?_).mpr (ae_of_all _ fun t => e.slope (-(t*a)))
  exact measurableSet_eq_fun (e.joint.comp hm) (hg.comp ((shift_joint i).comp hm)).neg

theorem identity (h : LogDerivative μ i G) (ha : μ ≪ product u) (hu : 0 < u i) (a : ℝ) :
    ∀ᵐ x ∂product u,
      pull u i (relative μ u) a x * exp (-p x (-a)) = relative μ u x * exp (-p x 0) := by
  filter_upwards [h.slices ha hu a,e.almost h.meas a] with x hx he
  obtain ⟨hi,hx,hx'⟩ := hx
  have hc : Continuous (fun t => c x (-(t*a)) * (-a)) :=
    ((e.cont x).comp (continuous_id.mul continuous_const).neg).mul continuous_const
  have hd (t : ℝ) : HasDerivAt (fun r => p x (-(r*a))) (c x (-(t*a)) * (-a)) t := by
    have ht : HasDerivAt (fun r => -(r*a)) (-a) t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const a).neg
    exact (e.deriv _ _).comp t ht
  have hh := slice_ode (R := fun t => pull u i (relative μ u) (t*a) x)
    hi hx hx' hc hd (by
      filter_upwards [he] with t ht
      simp only [ht,pull]; ring)
  simpa only [one_mul,zero_mul,neg_zero] using hh

theorem invariant (h : LogDerivative μ i G) (ha : μ ≪ product u) (hu : 0 < u i) (t : ℝ) :
    ∀ᵐ x ∂product u, quotient μ u V (shift i t x) = quotient μ u V x := by
  filter_upwards [e.identity h ha hu (-t),e.value t,e.value 0] with x he he₁ he₀
  simp only [pull,shiftFactor,neg_neg,he₁,he₀,shift_zero,add_zero,sub_neg_eq_add] at he
  let B := x i ^ 2/(2*u i)
  apply mul_right_cancel₀ (exp_pos B).ne'
  unfold quotient
  rw [mul_assoc,mul_assoc (relative μ u x),← exp_add,← exp_add]
  rw [mul_comm _ (relative μ u _),mul_assoc,← exp_add] at he
  convert he using 2 <;> unfold B <;> congr 1 <;> ring

end Along
end Kawasaki.Reversal
