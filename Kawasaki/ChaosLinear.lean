import Kawasaki.GaussianRotation
import Kawasaki.AllLp

/-! Finite-dimensional linear observations and their variances. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology
noncomputable section
namespace Kawasaki.Chaos
variable {ι τ Ω : Type} [Fintype ι] {u : ι → ℝ} {m p : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v B : ℝ} {X : Ω → ℝ}

def lin (a x : ι → ℝ) := ∑ i, a i * x i
def cov (u a b : ι → ℝ) := ∑ i, a i*b i*u i

theorem cov_self (hu : ∀ i, 0 ≤ u i) (a : ι → ℝ) : 0 ≤ cov u a a :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_self_nonneg (a i)) (hu i)

theorem cov_double (u a b : ι → ℝ) : cov (doubled u) a b = 2 * cov u a b := by
  rw [cov,cov,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by unfold doubled; ring

theorem lin_add (a x y : ι → ℝ) : lin a (x+y) = lin a x + lin a y := by
  simp [lin,mul_add,Finset.sum_add_distrib]

theorem lin_sub (a x y : ι → ℝ) : lin a (x-y) = lin a x - lin a y := by
  simp [lin,mul_sub,Finset.sum_sub_distrib]

theorem lin_meas (a : ι → ℝ) : Measurable (lin a) := by unfold lin; fun_prop

def linearForm (a : ι → ℝ) : StrongDual ℝ (ι → ℝ) :=
  ∑ i, a i • ContinuousLinearMap.proj i

theorem form_apply (a x : ι → ℝ) : linearForm a x = lin a x := by
  simp [linearForm,lin,ContinuousLinearMap.sum_apply]

theorem form_dual [DecidableEq ι] (a : ι → ℝ) (i : ι) :
    dualCoeff (linearForm a) i = a i := by
  simp [dualCoeff,form_apply,lin,Pi.single_apply]

theorem lin_law (hu : ∀ i, 0 ≤ u i) (a : ι → ℝ) :
    MeasurePreserving (lin a) (normalProduct u) (Quadratic.law (cov u a a)) := by
  classical
  refine ⟨lin_meas _,OU.Transform.law ?_ (lin_meas _) (cov_self hu a)⟩
  intro r
  have h := normalProduct_transform hu (linearForm (fun i => r*a i))
  have he : ∑ i, (r*a i)^2*u i = cov u a a * r^2 := by
    rw [cov,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [charFunDual_apply,form_apply,form_dual,he,lin,
    show ∀ (x : ι → ℝ), ∑ i, r*a i*x i = r*lin a x from
      fun x => by simp [lin,Finset.mul_sum,mul_assoc]] at h
  simpa only [OU.cf,charWave,Complex.ofReal_mul,Complex.ofReal_pow,neg_mul] using h

theorem lin_lp (hu : ∀ i, 0 ≤ u i) (a : ι → ℝ) :
    AllLp (normalProduct u) (lin a) :=
  fun p hp => (memLp_id_gaussianReal' p hp).comp_measurePreserving (lin_law hu a)

end Kawasaki.Chaos
