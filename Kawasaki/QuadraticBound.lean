import Kawasaki.QuadraticProduct

/-! Square summability of the variances controls the full logarithmic
normalization and a moment strictly above one for all finite tilts. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Quadratic
variable {ι Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {r v w p q C c : ℝ} {a d ν A M : ℝ}
variable {u : ι → ℝ} {S : Finset ι}

def logZ (u : ι → ℝ) (r : ℝ) := ∑' i, correction (r*u i)

theorem correction_sum (hs : Summable (fun i => u i^2)) (hc : 0 < c)
    (hr : ∀ i, c ≤ 1-r*u i) : Summable (fun i => correction (r*u i)) := by
  apply (hs.mul_left (r^2/(2*c))).of_nonneg_of_le
  · exact fun i => correction_nonneg (by linarith [hr i])
  intro i
  exact (correction_le hc (hr i)).trans_eq (by ring)

theorem logZ_bound (hs : Summable (fun i => u i^2)) (hc : 0 < c)
    (hr : ∀ i, c ≤ 1-r*u i) (S : Finset ι) : normalizer u r S ≤ logZ u r :=
  (correction_sum hs hc hr).sum_le_tsum S fun i _ => correction_nonneg (by linarith [hr i])

theorem likelihood_moment (hs : Summable (fun i => u i^2)) (hu : ∀ i, 0 < u i)
    (hr : ∀ i, r*u i < 1) (hp : 0 ≤ p) (hc : 0 < c)
    (hpr : ∀ i, c ≤ 1-p*r*u i) (S : Finset ι) :
    Integrable (fun x => likelihood u r S x ^ p) (product u) ∧
    (∫ x, likelihood u r S x ^ p ∂product u) ≤ exp (logZ u (p*r)) := by
  have hpr' : ∀ i, p*r*u i < 1 := fun i => by linarith [hpr i]
  simp only [likelihood_power]
  refine ⟨(likelihood_integrable hu hpr' S).const_mul _,?_⟩
  rw [integral_const_mul,likelihood_integral hu hpr',mul_one,exp_le_exp]
  exact (sub_le_self _ (mul_nonneg hp (Finset.sum_nonneg fun i _ =>
    correction_nonneg (hr i)))).trans (logZ_bound hs hc hpr S)

theorem larger_power (hc : 0 < c) (hr : ∀ i, c ≤ 1-r*u i) :
    ∃ p : ℝ, 1 < p ∧ ∀ i, c/2 ≤ 1-p*r*u i := by
  refine ⟨1+c/2,by linarith,fun i => ?_⟩
  linarith [hr i,mul_le_mul_of_nonneg_left (hr i) hc.le,sq_nonneg c]

end Kawasaki.Quadratic
