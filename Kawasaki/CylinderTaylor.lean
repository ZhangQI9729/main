import Kawasaki.ReverseEndpoint

/-! The deterministic Taylor estimate separates the drift, controlled
in L², from the martingale, controlled in L⁴. -/
open MeasureTheory Filter Set Real Finset
open scoped Topology ContDiff
noncomputable section
namespace Kawasaki.Reversal
variable {ι : Type} [Fintype ι] {K t : ℝ} {f : (ι → ℝ) → ℝ}

def partialAt (f : (ι → ℝ) → ℝ) (i : ι) (u : ι → ℝ) :=
  fderiv ℝ f u ((Pi.basisFun ℝ ι) i)

structure Test (f : (ι → ℝ) → ℝ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  diff : Differentiable ℝ f
  cont : Continuous (fderiv ℝ f)
  bound : ∀ u, ‖f u‖ ≤ K
  first : ∀ u, ‖fderiv ℝ f u‖ ≤ K
  lip : ∀ u v, ‖fderiv ℝ f v - fderiv ℝ f u‖ ≤ K * ‖v-u‖

theorem Test.of_Cb2 (hc : ContDiff ℝ 2 f) (hK : 0 ≤ K) (h : ∀ u, ‖f u‖ ≤ K)
    (h₁ : ∀ u, ‖fderiv ℝ f u‖ ≤ K) (h₂ : ∀ u, ‖fderiv ℝ (fderiv ℝ f) u‖ ≤ K) :
    Test f K := by
  refine ⟨hK,hc.differentiable (by norm_num),hc.continuous_fderiv (by norm_num),h,h₁,?_⟩
  have hd := (hc.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact fun u v => convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd x)
    (fun x _ => h₂ x) (mem_univ u) (mem_univ v)

theorem coordinate_sum (f : (ι → ℝ) → ℝ) (u y : ι → ℝ) :
    (fderiv ℝ f u) y = ∑ i, partialAt f i u * y i := by
  have he := congrArg (fderiv ℝ f u) ((Pi.basisFun ℝ ι).sum_repr y)
  rw [map_sum] at he
  simpa only [partialAt,Pi.basisFun_repr,map_smul,smul_eq_mul,mul_comm] using he.symm

theorem norm_square_sum (y : ι → ℝ) : ‖y‖^2 ≤ ∑ i, (y i)^2 := by
  have hp : 0 ≤ ∑ i, (y i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_le_sqrt_iff hp,Real.sqrt_sq (norm_nonneg _)]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => (y i)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))

namespace Test
variable (h : Test f K)
include h

theorem partial_cont (i : ι) : Continuous (partialAt f i) :=
  h.cont.clm_apply continuous_const

theorem partial_bound (i : ι) (u : ι → ℝ) : ‖partialAt f i u‖ ≤ K := by
  classical
  apply ((fderiv ℝ f u).le_opNorm _).trans
  rw [Pi.basisFun_apply,Pi.norm_single,norm_one,mul_one]
  exact h.first _

theorem taylor (u y : ι → ℝ) :
    ‖f (u+y) - f u - fderiv ℝ f u y‖ ≤ K*‖y‖^2 := by
  have hn : u + y ∈ Metric.closedBall u ‖y‖ := by simp [Metric.mem_closedBall,dist_eq_norm]
  have he := (convex_closedBall u ‖y‖).norm_image_sub_le_of_norm_fderiv_le'
    (φ := fderiv ℝ f u) (C := K*‖y‖) (fun x _ => h.diff x) (fun x hx =>
      (h.lip u x).trans (mul_le_mul_of_nonneg_left (by
        rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hx) h.nonneg))
    (Metric.mem_closedBall_self (norm_nonneg _)) hn
  simpa only [add_sub_cancel_left,mul_assoc,← sq] using he

theorem remainder (u v y a : ι → ℝ) (ht : 0 ≤ t)
    (he : ∀ i, y i = v i - u i - t * a i) :
    |f v - f u - ∑ i, partialAt f i u * y i| ≤ K * ∑ i, (t*|a i| + (y i)^2) := by
  have hv : v - (u+y) = t • a := by
    ext i
    simp only [Pi.sub_apply,Pi.add_apply,he,Pi.smul_apply,smul_eq_mul]; ring
  have ha : ‖a‖ ≤ ∑ i, |a i| := by
    rw [pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    exact single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have hl := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => h.diff z)
    (fun z _ => h.first z) (mem_univ (u+y)) (mem_univ v)
  rw [hv,norm_smul,Real.norm_of_nonneg ht] at hl
  rw [← coordinate_sum,← Real.norm_eq_abs,show f v - f u - fderiv ℝ f u y =
    (f v - f (u+y)) + (f (u+y) - f u - fderiv ℝ f u y) by ring,
    sum_add_distrib,← Finset.mul_sum,mul_add]
  apply (norm_add_le _ _).trans
  exact add_le_add (hl.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ha ht) h.nonneg))
    ((h.taylor _ _).trans (mul_le_mul_of_nonneg_left (norm_square_sum _) h.nonneg))

end Test
end Kawasaki.Reversal
