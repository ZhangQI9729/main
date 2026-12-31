import Kawasaki.FieldBracket

/-! §6. Resolvent limit of the complete covariation rate. -/
open MeasureTheory Finset Real Filter
open scoped Topology
noncomputable section
namespace Kawasaki
open Kac JumpSystem

theorem Kac.resNorm_const {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]
    {k : Kac I} {β α : ℝ} {m : ℤ} (e : B → I × I) (hα : 0 < α)
    (hm : ∑ σ, k.gibbs β m σ = 1) (c : ℝ) :
    k.resNorm β m e α (fun _ => c) ≤ |c| := by
  apply (k.resNorm_rms β m e hα _).trans
  rw [rms,← sum_mul,hm,one_mul,sqrt_sq_eq_abs]

variable {size : ℕ → ℕ} {K : ∀ n, Kac (Grid (size n))}
  {β q : ℕ → ℝ} {m : ℕ → ℤ} {p : ∀ n, Grid (size n) → ℝ}
  {W : ∀ n, Config (Grid (size n)) → ℝ} {a d g b ζ c D M ν : ℝ} {r : ℕ}
  (h : LatticeEstimates size K β q m p W a d g b ζ c D M r)

namespace LatticeEstimates
include h

theorem defect (s t : Finset Frequency) (z w : Spectrum) :
    Tendsto (fun n => (K n).resNorm (β n) (m n) (bonds (axes (size n)))
      (accel a b (mesh (size n))) ((K n).bracketDefect (β n) s t z w)) atTop (𝓝 0) := by
  obtain ⟨L,hL,hu⟩ := gradientWeight_bound s t z w
  let C := (replacementConstant 2 c g D * (4+√a) + 8*g)*M
  have he := ((mesh_pow (show 0 < b-ζ by linarith [h.b_lo,h.loss])).comp h.diverges).const_mul
    (2*L*C)
  rw [mul_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun n =>
    (K n).resNorm_nonneg _ _ _ _ (accel_positive h.a_pos _ _) _) ?_ he
  filter_upwards [h.estimates,h.diverges.eventually (eventually_ge_atTop 1)] with n hin hN
  have hα := accel_positive h.a_pos b (size n)
  apply ((K n).resNorm_sum (β n) (m n) (bonds (axes (size n))) hα univ _).trans
  apply (sum_le_sum (g := fun _ => L*(C*mesh (size n)^(b-ζ))) ?_).trans
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Function.comp_apply]
    push_cast
    exact le_of_eq (by ring)
  intro i _
  let φ := (K n).gradientWeight s t z w i
  have hφ (x) : |φ x / L| ≤ 1 := by
    rw [abs_div,abs_of_pos hL,div_le_iff₀ hL,one_mul]
    exact hu _ _ hin.2.1 i x
  have hx := (hin.1 i).bracket h.a_pos h.g_pos h.b_lo h.b_hi.le h.loss_pos.le h.loss.le
    h.kernel_constant h.annulus_constant h.moment_constant h.moment_order
    (axes_ne_zero hN i) _ hφ
  have he' : (K n).bracketAverage (β n) (axes (size n) i) φ =
      L • (K n).bracketAverage (β n) (axes (size n) i) (fun x => φ x/L) := by
    funext σ
    simp only [bracketAverage,Pi.smul_apply,smul_eq_mul,← mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by field_simp
  rw [he',(K n).resNorm_smul _ _ _ hα,abs_of_pos hL]
  exact mul_le_mul_of_nonneg_left hx hL.le

theorem bracket_limit (ha : 0 < a) (s t : Finset Frequency) (z w : Spectrum)
    (hg : LowFrequency size K a b ν (s ∪ t))
    (hm : ∀ᶠ n in atTop, ∑ σ, (K n).gibbs (β n) (m n) σ = 1) :
    Tendsto (fun n => (K n).resNorm (β n) (m n) (bonds (axes (size n)))
      (accel a b (mesh (size n))) (fun σ =>
        ((K n).gridHeat (β n) ha b).bracket ((K n).observable d b s z)
          ((K n).observable d b t w) σ - 1/(a*d^2)*gradientPair s t z w)) atTop (𝓝 0) := by
  have ht := smoothedPair_tendsto h.diverges (h.estimates.mono fun _ he => he.2.1)
    s t z w (fun k hk => symbol_tendsto h.mesh_limit (fun _ => mesh_pos _) ha h.b_hi (hg k hk))
  have he := ((h.defect s t z w).add (ht.sub_const (gradientPair s t z w)).abs).const_mul
    |1/(a*d^2)|
  rw [sub_self,abs_zero,add_zero,mul_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun n =>
    (K n).resNorm_nonneg _ _ _ _ (accel_positive ha _ _) _) ?_ he
  filter_upwards [hm] with n hmn
  have hα := accel_positive ha b (size n)
  let F := (K n).bracketDefect (β n) s t z w
  let u := (K n).smoothedPair s t z w - gradientPair s t z w
  have hx : (fun σ => ((K n).gridHeat (β n) ha b).bracket ((K n).observable d b s z)
      ((K n).observable d b t w) σ - 1/(a*d^2)*gradientPair s t z w) =
      (1/(a*d^2)) • (F + fun _ => u) := by
    funext σ
    rw [bracket_split_field,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    unfold F u; ring
  rw [hx,(K n).resNorm_smul _ _ _ hα]
  exact mul_le_mul_of_nonneg_left (((K n).resNorm_add _ _ _ hα _ _).trans
    (add_le_add le_rfl (resNorm_const _ hα hmn _))) (abs_nonneg _)

end LatticeEstimates
end Kawasaki
