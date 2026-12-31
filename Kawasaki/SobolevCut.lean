import Kawasaki.NoiseVariance
import Kawasaki.GridBernstein
import Kawasaki.GridTranslation

/-! Smooth cutoff tails of the regular component. We retain one
quarter of a derivative after the grid Bernstein estimate. -/
open MeasureTheory Filter Real Finset
open scoped Topology ENNReal
noncomputable section
namespace Kawasaki.Auxiliary
open Chaos
variable {N j : ℕ} {ρ : Plane → ℝ} {s t : ℝ} {f g : Grid N → ℝ}

theorem gn_sob (H : Cutoff ρ) (s : ℝ) (f : Grid N → ℝ) :
    gn ρ s f ^ 2 ≤ (65^2 * sobConstant^|s+1|) * gridHSq (s+1) (cx f) := by
  have ht := gridHSq_nonneg (s+1) (cx f)
  have := sobConstant_pos
  apply (Real.le_sqrt (gn_pos _ _ _) (by positivity)).mp
  apply gridNorm_le.mpr
  intro j hj
  let g := gridBlock ρ j (cx f)
  have hu : 0 ≤ gridL2Sq g := by unfold gridL2Sq; positivity
  have hb : ‖g‖ ≤ 65*(2:ℝ)^j * √(gridL2Sq g) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (H.grid_bernstein hj _)
  apply (mul_le_mul_of_nonneg_left hb (Kawasaki.weight_pos _ _).le).trans
  apply Real.le_sqrt_of_sq_le
  have he : dyadicWeight (2*(s+1)) j * gridL2Sq g ≤
      sobConstant^|s+1| * gridHSq (s+1) (cx f) := by
    apply le_trans _ (H.grid_sobolev (s+1) (cx f)).2
    exact single_le_sum (f := fun i => dyadicWeight (2*(s+1)) i *
      gridL2Sq (gridBlock ρ i (cx f))) (fun i _ => mul_nonneg
        (Kawasaki.weight_pos _ _).le (by unfold gridL2Sq; positivity)) hj
  rw [weight_sq,weight_add, show dyadicWeight 1 j = (2:ℝ)^j by simp [dyadicWeight]] at he
  rw [mul_pow,mul_pow,Real.sq_sqrt hu]
  linarith

theorem cx_gridCut (H : Cutoff ρ) (ht : 0 < t) (f : Grid N → ℝ) :
    cx (gridCut ρ t f) = gridOp (cutSymbol ρ t) (cx f) := by
  funext x
  rw [cx,H.gridCut_eq ht,← H.ext_cut ht,extension_restrict]
  rfl

theorem gridCut_add (ρ : Plane → ℝ) (t : ℝ) (f g : Grid N → ℝ) :
    gridCut ρ t (f+g) = gridCut ρ t f + gridCut ρ t g := by
  funext x
  simp only [gridCut,gridOp_conv,convGrid,Pi.add_apply,Complex.ofReal_add,mul_add,
    sum_add_distrib,Complex.add_re]

theorem cut_weight (H : Cutoff ρ) (ht : 0 < t) (k : Frequency) :
    t^(1/4:ℝ) * ((1+omega k)^(5/4:ℝ) * (1-cutSymbol ρ t k)^2) ≤
      (1+omega k)^(3/2:ℝ) := by
  have ho := omega_weight_pos k
  rcases le_or_gt (freqLen k) t with hk|hk
  · rw [H.one ht hk,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,mul_zero]
    positivity
  have hx : t ≤ 1+omega k := by
    rw [omega_len]
    have hπ : 1 ≤ 4*π^2 := by nlinarith [Real.two_le_pi]
    nlinarith [mul_le_mul_of_nonneg_right hπ (sq_nonneg (freqLen k)),
      sq_nonneg (freqLen k-1/2)]
  have hv : (1-cutSymbol ρ t k)^2 ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr (H.cut_le_one _ _)) (sub_le_self _ (H.nonneg _))
  rw [show (3:ℝ)/2 = 1/4+5/4 by norm_num,Real.rpow_add ho]
  exact mul_le_mul (Real.rpow_le_rpow ht.le hx (by norm_num))
    (mul_le_of_le_one_right (by positivity) hv) (by positivity) (by positivity)

theorem sob_cut (H : Cutoff ρ) (ht : 0 < t) (f : Grid N → ℝ) :
    gridHSq (5/4) (cx (f - gridCut ρ t f)) ≤
      (t^(1/4:ℝ))⁻¹ * gridHSq (3/2) (cx f) := by
  rw [le_inv_mul_iff₀ (by positivity),gridHSq,gridHSq,mul_sum]
  refine sum_le_sum fun k hk => ?_
  have he : dft (cx (f-gridCut ρ t f)) (index N k) =
      ((1-cutSymbol ρ t k : ℝ):ℂ) * dft (cx f) (index N k) := by
    rw [show cx (f-gridCut ρ t f) = cx f-cx (gridCut ρ t f) by funext x; simp [cx],
      cx_gridCut H ht]
    have hs (u v : Grid N → ℂ) (i) : dft (u-v) i = dft u i - dft v i := by
      simp only [dft,rawFT,Pi.sub_apply,sub_mul,sum_sub_distrib,sub_div]
    rw [hs,gridOp_dft,centered_index (mem_freqBox.mp hk)]
    push_cast
    ring
  rw [he,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_assoc _ _ (‖_‖^2),← mul_assoc _ _ (‖_‖^2)]
  exact mul_le_mul_of_nonneg_right (cut_weight H ht _) (sq_nonneg _)

end Kawasaki.Auxiliary
