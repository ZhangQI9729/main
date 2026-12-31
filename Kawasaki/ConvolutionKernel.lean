import Kawasaki.ConvolutionDrivers

/-! Exact two-time covariance and sharp variance bound for increments of the past stochastic integral. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology NNReal ENNReal
noncomputable section
namespace Kawasaki.Convolution
variable {a d ν s t T D M r : ℝ} {i j : RealMode}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
open RealMode
variable {ξ : Isonormal P SpaceTime} {hν : 0 < ν}

theorem positive (hν : 0 < ν) (i : RealMode) : 0 < OU.damping ν 0 i :=
  OU.damping_pos hν (by positivity) i

def kernel (a d : ℝ) (hν : 0 < ν) (t : ℝ) (i : RealMode) : SpaceTime :=
  source a d i (decay_lp (positive hν i) t)

theorem kernel_inner (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hst : s ≤ t) (i j : RealMode) :
    inner ℝ (kernel a d hν s i) (kernel a d hν t j) =
      if i = j then weight (wickScale a d ν) i * exp (-(OU.damping ν 0 i * (t-s))) else 0 := by
  rw [kernel,kernel,source_inner ha hd]
  by_cases he : i = j
  · subst j
    rw [if_pos rfl,if_pos rfl,decay_integral (positive hν i) hst,weight,wickScale,
      OU.damping,sub_zero]
    have hi := rate_pos i
    field_simp
  · rw [if_neg he,if_neg he,mul_zero]

theorem kernel_norm (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (t : ℝ) (i : RealMode) :
    ‖kernel a d hν t i‖^2 = weight (wickScale a d ν) i := by
  rw [← real_inner_self_eq_norm_sq,kernel_inner ha hd hν le_rfl,if_pos rfl,sub_self,
    mul_zero,neg_zero,exp_zero,mul_one]

theorem kernel_incr (ha : 0 < a) (hd : 0 < d) (hν : 0 < ν) (hst : s ≤ t) (i : RealMode) :
    ‖kernel a d hν t i - kernel a d hν s i‖^2 ≤ (1/(a*d^2)*rate i)*(t-s) := by
  rw [norm_sub_sq_real,kernel_norm ha hd,kernel_norm ha hd,real_inner_comm,
    kernel_inner ha hd hν hst,if_pos rfl]
  have hD : 0 < wickScale a d ν := by unfold wickScale; positivity
  have hi := rate_pos i
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-(OU.damping ν 0 i*(t-s))))
    (RealMode.weight_pos hD i).le
  have heq : 2*weight (wickScale a d ν) i*OU.damping ν 0 i = 1/(a*d^2)*rate i := by
    rw [weight,wickScale,OU.damping,sub_zero]
    field_simp
  rw [← heq]
  linarith

end Kawasaki.Convolution

