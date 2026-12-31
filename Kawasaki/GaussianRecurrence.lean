import Kawasaki.ChaosLinear

/-! All Gaussian moments, with a quantitative even-moment bound. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology
noncomputable section
namespace Kawasaki.Chaos
variable {ι τ Ω : Type} [Fintype ι] {u : ι → ℝ} {m p : ℕ}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v B : ℝ} {X : Ω → ℝ}

theorem deriv_exp_sq (v : ℝ) :
    deriv (fun t => exp (v*t^2/2)) = fun t => v*(t*exp (v*t^2/2)) := by
  funext t
  rw [deriv_exp (by fun_prop),deriv_div_const,deriv_const_mul _ (by fun_prop)]
  simp
  ring

theorem exp_moment (v : ℝ) (m : ℕ) :
    iteratedDeriv (m+2) (fun t => exp (v*t^2/2)) 0 =
    (m+1:ℝ)*v * iteratedDeriv m (fun t => exp (v*t^2/2)) 0 := by
  rw [iteratedDeriv_succ',deriv_exp_sq,iteratedDeriv_const_mul_field]
  erw [iteratedDeriv_fun_mul (f := id) (g := fun t => exp (v*t^2/2)) (by fun_prop) (by fun_prop),
    Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · simp [iteratedDeriv_id]; ring
  · intro i _ hi
    simp [iteratedDeriv_id,hi]

omit [IsProbabilityMeasure P] in
theorem gauss_pair (h : MeasurePreserving X P (Quadratic.law v)) (hv : 0 ≤ v) (m : ℕ) :
    (∫ x, (X x)^(m+2) ∂P) = (m+1:ℝ)*v * ∫ x, (X x)^m ∂P := by
  have he (j : ℕ) : (∫ x, X x ^ j ∂P) = iteratedDeriv j (fun t => exp (v*t^2/2)) 0 := by
    rw [← integral_map h.measurable.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^j) _),h.map_eq,Quadratic.law]
    have ht := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v.toNNReal)
      (by simp) j
    simp only [mgf_fun_id_gaussianReal,zero_mul,zero_add,Real.coe_toNNReal _ hv,Pi.pow_apply] at ht
    exact ht.symm
  rw [he,he,exp_moment]

theorem gauss_moment (h : MeasurePreserving X P (Quadratic.law v)) (hv : 0 ≤ v) (p : ℕ) :
    (∫ x, (X x)^(2*p) ∂P) ≤ (2*p*v)^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ,gauss_pair h hv]
    push_cast
    rw [pow_succ']
    exact mul_le_mul (by nlinarith) (ih.trans (by gcongr; linarith))
      (integral_nonneg fun _ => by rw [pow_mul]; positivity) (by positivity)

end Kawasaki.Chaos
