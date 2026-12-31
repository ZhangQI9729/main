import Kawasaki.RotationWave

/-! The Gaussian terms cancel exactly in the derivative of the
rotated law. The residual is a single scalar random weight. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Reversal
open Chaos
variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u r θ : ι → ℝ} {X : Ω → ι → ℝ} {g : ι → Ω → ℝ} {i : ι} {t : ℝ}

open Complex (I)

omit [Fintype ι] in
theorem cosine_deriv (r θ : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => cpart r θ s i) (-(r i)*spart r θ t i) t := by
  convert (((hasDerivAt_id' t).const_mul (r i)).cos.const_mul (θ i)) using 1
  simp only [spart]; ring

omit [Fintype ι] in
theorem sine_deriv (r θ : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => spart r θ s i) (r i*cpart r θ t i) t := by
  convert (((hasDerivAt_id' t).const_mul (r i)).sin.const_mul (θ i)) using 1
  simp only [cpart]; ring

theorem Stein.deriv (h : Stein P X u g) (r θ : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s => cf (P.prod (normalProduct u)) (rotate X r s) θ)
      (moment (P.prod (normalProduct u)) (rotate X r t) θ (rotationWeight g r)) t := by
  have hx := cf_deriv h.meas (fun i => (h.xLp i).integrable (by norm_num))
    (b := fun t i => -(r i)*spart r θ t i) (cosine_deriv r θ) (C := fun i => |r i| * |θ i|)
    (fun t i => by
      simp only [spart,abs_mul,abs_neg]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)) (abs_nonneg _)) t
  have hy := cf_deriv (P := normalProduct u) (X := id) measurable_id
    (fun i => (normal_lp u i).integrable) (b := fun t i => r i*cpart r θ t i)
    (sine_deriv r θ) (C := fun i => |r i| * |θ i|)
    (fun t i => by
      simp only [cpart,abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)) (abs_nonneg _)) t
  simp_rw [cf_rotate]
  rw [rotate_moment h.meas (fun i => (h.gLp i).integrable (by norm_num))]
  convert hx.mul hy using 1
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,id_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.identity,gaussian_ibp (fun i => (h.positive i).le)]
  push_cast
  ring

end Kawasaki.Reversal
