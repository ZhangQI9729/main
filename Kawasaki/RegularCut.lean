import Kawasaki.GridMomentRules

/-! From H^{3/2} to the positive grid norm and to cutoff convergence.
The deterministic mean is left unchanged by every positive cutoff. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Chaos
variable {N j : ℕ} {ρ : Plane → ℝ} {s t : ℝ} {f g : Grid N → ℝ}

theorem gridCut_const (H : Cutoff ρ) (ht : 0 < t) (m : ℝ) :
    gridCut ρ t (fun _ : Grid N => m) = fun _ => m := by
  funext x
  have he : ∑ y, stencil N (cutSymbol ρ t) (x-y) = (1:ℂ) := by
    convert Equiv.sum_comp (Equiv.subLeft x) (stencil N (cutSymbol ρ t)) using 1
    rw [stencil_sum,H.one ht (by simpa using ht.le),Complex.ofReal_one]
  simp only [gridCut,gridOp_conv,convGrid,← sum_mul,he,one_mul,Complex.ofReal_re]

theorem gridHSq_mono (ht : t ≤ s) (f : Grid N → ℂ) : gridHSq t f ≤ gridHSq s f :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le
    (le_add_of_nonneg_right (omega_nonneg k)) ht) (sq_nonneg _)

def sobLoss : ℝ := 65^2 * sobConstant^|(1:ℝ)/4+1|

theorem gn_quarter (H : Cutoff ρ) (f : Grid N → ℝ) :
    gn ρ (1/4) f ^ 2 ≤ sobLoss * gridHSq (5/4) (cx f) := by
  rw [show (5:ℝ)/4 = 1/4+1 by norm_num]
  exact gn_sob H _ _

namespace Ensemble
variable (S : Ensemble)

def Regular := Moments atTop S.P (fun n w => gridHSq (3/2) (cx (S.Y n w)))

def cutU (ρ : Plane → ℝ) (i : ℕ × ℕ) (w : State (S.size i.2)) := gridCut ρ i.1 (S.U i.2 w)

theorem size_iter : Tendsto (fun i : ℕ × ℕ => S.size i.2) iter atTop := S.hn.comp iter_snd

variable {S} (h : S.Regular)
include h

theorem Regular.positive (H : Cutoff ρ) : GridMom atTop S.P ρ (1/4) S.Y := by
  have hl : 0 ≤ sobLoss := by have := sobConstant_pos; unfold sobLoss; positivity
  apply Moments.of_square
  apply ((Moments.const sobLoss).mul h).mono
  refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (gn_quarter H _).trans ((mul_le_mul_of_nonneg_left
    (gridHSq_mono (by norm_num : (5:ℝ)/4 ≤ 3/2) _) hl).trans (le_abs_self _))

theorem Regular.full (H : Cutoff ρ) : GridMom atTop S.P ρ (1/4) S.U := by
  have hu : GridMom atTop S.P ρ (1/4) (fun n _ => (1 : Grid (S.size n) → ℝ)) :=
    GridMom.one H _
  apply ((hu.scale S.mean).add (h.positive H)).congr
  refine Eventually.of_forall fun _ => ae_of_all _ fun _ => ?_
  funext x
  simp only [U,Pi.add_apply,Pi.one_apply,mul_one]

theorem Regular.tail {Ψ : ℕ → Plane → ℝ} (G : ∀ j, Cutoff (Ψ j)) (H : Cutoff ρ) :
    GridFade iter S.joint ρ (1/4) (fun i w => S.U i.2 w - S.cutU (Ψ i.1) i w) := by
  have hl : 0 ≤ sobLoss := by have := sobConstant_pos; unfold sobLoss; positivity
  have ht : Tendsto (fun i : ℕ × ℕ => ((i.1:ℝ)^(1/4:ℝ))⁻¹) iter (𝓝 0) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp
      (tendsto_natCast_atTop_atTop.comp iter_fst)).inv_tendsto_atTop
  have he : Fading iter S.joint (fun i _ => ((i.1:ℝ)^(1/4:ℝ))⁻¹) := Fading.scalar ht
  have hv : Moments iter S.joint (fun i w => gridHSq (3/2) (cx (S.Y i.2 w))) :=
    Moments.comp (P := S.P) (k := Prod.snd) (f := fun n w => gridHSq (3/2) (cx (S.Y n w))) h iter_snd
  apply Fading.of_square
  apply ((he.mul hv).mul (Moments.const sobLoss)).mono
  filter_upwards [iter_fst.eventually (eventually_gt_atTop 0)] with i hi
  refine ae_of_all _ fun w => ?_
  have hj : (0:ℝ) < i.1 := by exact_mod_cast (show 0 < i.1 from hi)
  have hx : S.U i.2 w - S.cutU (Ψ i.1) i w = S.Y i.2 w-gridCut (Ψ i.1) i.1 (S.Y i.2 w) := by
    have hu : S.U i.2 w = (fun _ => S.M i.2) + S.Y i.2 w := rfl
    rw [cutU,hu,gridCut_add,gridCut_const (G i.1) hj,add_sub_add_left_eq_sub]
  rw [hx,abs_of_nonneg (sq_nonneg _),mul_comm _ sobLoss]
  exact (gn_quarter H _).trans ((mul_le_mul_of_nonneg_left
    (sob_cut (G i.1) hj _) hl).trans (le_abs_self _))

end Ensemble
end Kawasaki.Auxiliary
