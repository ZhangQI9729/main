import Kawasaki.JumpSystem

/-! Stochasticity of the exponential semigroup by uniformization. -/
open Filter Finset
noncomputable section
namespace Kawasaki.JumpSystem
variable {S B : Type*} [Fintype S] [Fintype B] (J : JumpSystem S B)

def ceiling := ∑ x, ∑ b, J.rate x b

theorem ceiling_nonneg : 0 ≤ J.ceiling :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => J.nonneg _ _

theorem rate_sum (x : S) : ∑ b, J.rate x b ≤ J.ceiling :=
  single_le_sum (f := fun y => ∑ b, J.rate y b)
    (fun _ _ => sum_nonneg fun _ _ => J.nonneg _ _) (mem_univ x)

theorem shift_positive {f : S → ℝ} (hf : ∀ x, 0 ≤ f x) (x : S) :
    0 ≤ J.L f x + J.ceiling * f x := by
  rw [L_apply]
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  linarith [sum_nonneg (s := univ) (fun b _ => mul_nonneg (J.nonneg x b) (hf (J.dest x b))),
    mul_le_mul_of_nonneg_right (J.rate_sum x) (hf x)]

omit [Fintype B] in
theorem exp_smul_identity (t : ℝ) :
    NormedSpace.exp (t • (1 : Op S)) = Real.exp t • (1 : Op S) := by
  rw [← Algebra.algebraMap_eq_smul_one,← Algebra.algebraMap_eq_smul_one,Real.exp_eq_exp_ℝ]
  exact (NormedSpace.map_exp (algebraMap ℝ (Op S)) (continuous_algebraMap ℝ (Op S)) t).symm

omit [Fintype B] in
theorem exp_nonneg {A : Op S} (hA : ∀ f : S → ℝ, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ A f x)
    {f : S → ℝ} (hf : ∀ x, 0 ≤ f x) (x : S) : 0 ≤ NormedSpace.exp A f x := by
  have hh (n : ℕ) : ∀ z, 0 ≤ (A^n) f z := by
    induction n with
    | zero => rw [pow_zero]; exact hf
    | succ n ih => rw [pow_succ']; exact hA _ ih
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL (evaluation f x)
  apply h.nonneg
  intro n
  exact mul_nonneg (show (0:ℝ) ≤ (n.factorial:ℝ)⁻¹ by positivity) (hh _ _)

theorem P_nonneg {t : ℝ} (ht : 0 ≤ t) {f : S → ℝ} (hf : ∀ x, 0 ≤ f x) (x : S) :
    0 ≤ J.P t f x := by
  letI : NormedAlgebra ℚ (Op S) := .restrictScalars ℚ ℝ (Op S)
  have he : ∀ g : S → ℝ, (∀ z, 0 ≤ g z) → ∀ z,
      0 ≤ (t • J.L + (t*J.ceiling) • (1 : Op S)) g z := by
    intro g hg z
    change 0 ≤ t*J.L g z + t*J.ceiling*g z
    rw [mul_assoc,← mul_add]
    exact mul_nonneg ht (J.shift_positive hg z)
  have h := exp_nonneg he hf x
  rw [NormedSpace.exp_add_of_commute ((Commute.one_right _).smul_right _),
    exp_smul_identity,ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,map_smul,Pi.smul_apply,smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (Real.exp_pos _)

theorem P_mono {t : ℝ} (ht : 0 ≤ t) {f g : S → ℝ} (h : ∀ x, f x ≤ g x) (x : S) :
    J.P t f x ≤ J.P t g x := by
  have he := J.P_nonneg ht (f := g-f) (fun x => sub_nonneg.mpr (h x)) x
  rwa [map_sub,Pi.sub_apply,sub_nonneg] at he

theorem P_abs {t M : ℝ} (ht : 0 ≤ t) {f : S → ℝ} (h : ∀ x, |f x| ≤ M) (x : S) :
    |J.P t f x| ≤ M := by
  have hl := J.P_mono ht (f := fun _ => -M) (g := f) (fun z => (abs_le.mp (h z)).1) x
  have hu := J.P_mono ht (g := fun _ => M) (f := f) (fun z => (abs_le.mp (h z)).2) x
  rw [P_const] at hl hu
  exact abs_le.mpr ⟨hl,hu⟩

variable [DecidableEq S]

def point (y z : S) : ℝ := if z = y then 1 else 0
def transition (t : ℝ) (x y : S) := J.P t (point y) x

theorem transition_nonneg {t : ℝ} (ht : 0 ≤ t) (x y : S) : 0 ≤ J.transition t x y :=
  J.P_nonneg ht (fun z => by simp [point]; split <;> norm_num) x

theorem transition_apply (t : ℝ) (x : S) (f : S → ℝ) :
    ∑ y, J.transition t x y*f y = J.P t f x := by
  have he : ∑ y, f y • point y = f := by
    funext z; simp [sum_apply,point,mul_ite]
  conv_rhs => rw [← he]
  simp only [map_sum,map_smul,sum_apply,Pi.smul_apply,smul_eq_mul,transition]
  exact sum_congr rfl fun y _ => mul_comm _ _

theorem transition_sum (t : ℝ) (x : S) : ∑ y, J.transition t x y = 1 := by
  simpa only [mul_one,P_const] using J.transition_apply t x (fun _ => 1)

theorem transition_comp (t s : ℝ) (x z : S) :
    ∑ y, J.transition t x y*J.transition s y z = J.transition (t+s) x z := by
  rw [transition_apply,transition]
  exact congrFun (J.chapman t s (point z)) x

end Kawasaki.JumpSystem
