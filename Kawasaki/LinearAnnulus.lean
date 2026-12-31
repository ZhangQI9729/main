import Kawasaki.AnnularPowers

/-! §5, l:ann. Pointwise bound on the averaged linear residual for every
configuration, leaving only the maximum local field as a random variable. -/
open Filter Finset Real
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.AnnularProfile
variable {P F : Plane → ℝ} {g b R : ℝ} {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
    (h : AnnularProfile P) (hp : ContDiff ℝ ∞ P) (hf : RadialProfile F R)
    (hn : Tendsto size atTop atTop) (hg : 0 < g) (hb : 1/2 ≤ b) (hb' : b < 1)
    (hk : ∀ᶠ n in atTop, (K n).Sampled F (rangeParam g b (mesh (size n))))
include h hp hf hn hg hb hb' hk

theorem partial_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ σ x,
      let p := annularSample P b (size n)
      let u := annularError g b (mesh (size n))
      |∑ j ∈ range m, avg (((K n).defect^[j+1]) p) ((K n).field σ) x| ≤
        C * u * (K n).maxField σ := by
  induction m with
  | zero =>
    refine ⟨1,zero_lt_one,Eventually.of_forall fun n σ _ => ?_⟩
    simp only [range_zero, sum_empty, abs_zero, one_mul]
    exact mul_nonneg (annularError_pos hg hb (mesh_pos _) (mesh_le_one _)).le
      ((K n).maxField_nonneg σ)
  | succ m ih =>
    obtain ⟨C,hc,hi⟩ := ih
    obtain ⟨B,hB,hbnd⟩ := h.convp hp hf hn hg hb hb' hk (m+1)
    have hu := annularError_limit hn hb hb' hg
    refine ⟨C+B, by positivity, ?_⟩
    filter_upwards [hi,hbnd,hu.eventually (ge_mem_nhds zero_lt_one)] with n ht hv h1
    intro σ x
    dsimp only
    rw [sum_range_succ, add_mul, add_mul]
    apply (abs_add_le _ _).trans
    refine add_le_add (ht σ x) ?_
    have h0 := annularError_pos hg hb (mesh_pos (size n)) (mesh_le_one _)
    have hh : annularError g b (mesh (size n))^(m+1) ≤ annularError g b (mesh (size n)) := by
      rw [pow_succ]; exact mul_le_of_le_one_left h0.le (pow_le_one₀ h0.le h1)
    exact (avg_bound _ ((K n).maxField_ge σ) _).trans
      (mul_le_mul_of_nonneg_right (hv.trans (mul_le_mul_of_nonneg_left hh hB.le))
        ((K n).maxField_nonneg _))

theorem linear :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ σ x,
      let ε := mesh (size n)
      let γ := rangeParam g b ε
      let u := annularError g b ε
      |avg (annularSample P b (size n)) ((K n).defect (spin σ)) x| ≤
        C * u * (γ + (K n).maxField σ) := by
  obtain ⟨m,D,hD,hd⟩ := annular_order hg hb hb'
  obtain ⟨A,hA,ha⟩ := h.partial_bound hp hf hn hg hb hb' hk m
  obtain ⟨B,hB,hbnd⟩ := h.convp hp hf hn hg hb hb' hk (m+1)
  refine ⟨A+B*D,by positivity,?_⟩
  filter_upwards [ha,hbnd,hk] with n h1 h2 h3
  intro σ x
  let p := annularSample P b (size n)
  let ε := mesh (size n)
  let γ := rangeParam g b ε
  let u := annularError g b ε
  have hu : 0 < u := annularError_pos hg hb (mesh_pos _) (mesh_le_one _)
  have hγ : 0 < γ := range_positive hg _ _
  have ht : |avg (((K n).defect^[m+1]) p) (spin σ) x| ≤ B*D*u*γ := by
    apply (avg_bound _ (fun y => (spin_abs σ y).le) _).trans
    rw [mul_one]
    apply h2.trans
    rw [pow_succ, mul_assoc B D, mul_assoc B]
    apply mul_le_mul_of_nonneg_left _ hB.le
    exact (mul_le_mul_of_nonneg_right (hd _ (mesh_pos _) (mesh_le_one _)) hu.le).trans_eq
      (by unfold u γ ε; ring)
  dsimp only
  rw [Kac.series h3.invariant _ _ m]
  apply (abs_add_le _ _).trans
  apply (add_le_add (h1 σ x) ht).trans
  change A*u*(K n).maxField σ + _ ≤ (A+B*D)*u*(γ+(K n).maxField σ)
  have := (K n).maxField_nonneg σ
  linarith [show 0 ≤ A*u*γ by positivity,
    show 0 ≤ B*D*u*(K n).maxField σ by positivity]

end Kawasaki.AnnularProfile
