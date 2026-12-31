import Kawasaki.EnergyWork

/-! Convergence to the homogeneous H⁻¹ norm and estimates for
finite-energy perturbations of the driving paths. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace Kawasaki.Energy
open RealMode Comparison
variable {ρ : Plane → ℝ} {H : Cutoff ρ} {J N m n : ℕ}
  {x y z f g u v : Rough H} {i : RealMode} {a d M ν A χ T C D E G B K ζ t s : ℝ}

def loc (x : Rough H) := place H roughOrder x

theorem loc_cont (H : Cutoff ρ) : Continuous (loc (H := H)) :=
  place_cont H (by norm_num [roughOrder])

theorem loc_sub (x y : Rough H) : loc (x-y) = loc x - loc y :=
  place_sub (by norm_num [roughOrder]) x y

theorem loc_mode (x : Rough H) (i : RealMode) : Comparison.mode i x = √(rate i)*loc x i :=
  (congrFun (place_mode (by norm_num [roughOrder]) x) i).symm

theorem project_mode (J : ℕ) (x : Rough H) (i : RealMode) :
    project J x i = √(rate i)*(filterMode ρ J i*loc x i) := by
  rw [project_eq,loc_mode,mul_left_comm]

theorem mSq_eq (J : ℕ) (x : Rough H) :
    mSq J x = ∑ i ∈ cut (2*J), (filterMode ρ J i*loc x i)^2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [project_mode,mul_pow,sq_sqrt (rate_pos _).le,mul_div_cancel_left₀ _ (rate_pos _).ne']

theorem filtered_le (H : Cutoff ρ) (J : ℕ) (i : RealMode) (u : ℝ) :
    (filterMode ρ J i*u)^2 ≤ u^2 := by
  rw [mul_pow]
  have he : 0 ≤ filterMode ρ J i := H.nonneg _
  have ht : filterMode ρ J i ≤ 1 := H.cut_le_one _ _
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

theorem mSq_le (J : ℕ) (x : Rough H) : mSq J x ≤ ‖loc x‖^2 := by
  rw [mSq_eq,← (phase_square (loc x)).tsum_eq]
  exact (Finset.sum_le_sum fun i _ => filtered_le H J i _).trans
    ((phase_square (loc x)).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _))

theorem mSq_limit (x : Rough H) : Tendsto (fun J => mSq J x) atTop (𝓝 (‖loc x‖^2)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((phase_square (loc x)).comp cut_cofinal) tendsto_const_nhds _ (Eventually.of_forall fun _ => mSq_le _ _)
  filter_upwards [eventually_gt_atTop 0] with J hJ
  rw [Function.comp_apply,mSq_eq]
  have ht : cut J ⊆ cut (2*J) := fun i hi =>
    mem_cut.mpr ((mem_cut.mp hi).trans (by exact_mod_cast (show J ≤ 2*J by omega)))
  have he (i : RealMode) (hi : i ∈ cut J) : filterMode ρ J i = 1 :=
    H.one (by positivity) (mem_cut.mp hi)
  exact (Finset.sum_congr rfl (s₁ := cut J) fun i hi =>
    show (loc x i)^2 = (filterMode ρ J i*loc x i)^2 by rw [he i hi,one_mul]).le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _))

def injected (J : ℕ) (x : Rough H) (b : Phase) :=
  ∑ i ∈ cut (2*J), project J x i / rate i *
    (filterMode ρ J i * (√(rate i)*b i))

theorem injection (J : ℕ) (x : Rough H) (b : Phase) (k : ℝ) :
    2*injected J x b ≤ (1-2*k)*mSq J x + ‖b+k • loc x‖^2 := by
  rw [← (phase_square (b+k • loc x)).tsum_eq]
  apply le_trans _ (add_le_add le_rfl
    ((phase_square (b+k • loc x)).summable.sum_le_tsum (cut (2*J)) (fun _ _ => sq_nonneg _)))
  rw [injected,mSq_eq,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,project_mode]
  have he : √(rate i) * (filterMode ρ J i*loc x i) / rate i *
      (filterMode ρ J i * (√(rate i)*b i)) = filterMode ρ J i^2*loc x i*b i := by
    have hi := rate_pos i
    field_simp
    ring_nf
    simp only [sq_sqrt hi.le]
    ring
  rw [he]
  linarith [filtered_le H J i (b i + k*loc x i),
    sq_nonneg (filterMode ρ J i*(b i + k*loc x i - loc x i))]

end Kawasaki.Energy

