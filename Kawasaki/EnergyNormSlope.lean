import Kawasaki.EnergyPowerLipschitz
import Mathlib.Analysis.Convex.Deriv

/-! One-sided derivatives of a supremum norm along a differentiable curve. -/
open MeasureTheory Filter Real Set
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
namespace Kawasaki.Energy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y v w : E}
  {f g : ℝ → E} {a b c r u : ℝ} {S : Set ℝ}


theorem norm_slope_compare (he : f 0 = g 0) (t : ℝ) :
    ‖_root_.slope (fun s => ‖f s‖) 0 t - _root_.slope (fun s => ‖g s‖) 0 t‖ ≤
      ‖_root_.slope f 0 t - _root_.slope g 0 t‖ := by
  simp only [slope_def_module,he,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (abs_nonneg _)

theorem norm_slope_le (f : ℝ → E) (t : ℝ) :
    ‖_root_.slope (fun s => ‖f s‖) 0 t‖ ≤ ‖_root_.slope f 0 t‖ := by
  simp only [slope_def_module,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (abs_nonneg _)

theorem norm_tangent (hf : HasDerivAt f v 0) (hg : HasDerivAt g v 0) (he : f 0 = g 0)
    (h : HasDerivWithinAt (fun s => ‖g s‖) a S 0) :
    HasDerivWithinAt (fun s => ‖f s‖) a S 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at h ⊢
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp (hf.hasDerivWithinAt (s := S))).sub
    (hasDerivWithinAt_iff_tendsto_slope.mp (hg.hasDerivWithinAt (s := S)))
  rw [sub_self] at ht
  have hd : Tendsto (fun t => _root_.slope (fun s => ‖f s‖) 0 t - _root_.slope (fun s => ‖g s‖) 0 t)
      (𝓝[S \ {0}] 0) (𝓝 0) := by
    apply squeeze_zero_norm (norm_slope_compare he)
    simpa only [norm_zero] using ht.norm
  simpa only [Pi.add_apply,sub_add_cancel,zero_add] using hd.add h

def normRay (x v : E) (t : ℝ) := ‖x + t • v‖

theorem normRay_convex (x v : E) : ConvexOn ℝ univ (normRay x v) := by
  refine ⟨convex_univ,?_⟩
  intro s _ t _ a b ha hb he
  have h : x + (a • s + b • t) • v = a • (x + s • v) + b • (x + t • v) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul,smul_smul,smul_smul,← add_smul]
    rfl
  unfold normRay
  rw [h,smul_eq_mul,smul_eq_mul]
  have hh := norm_add_le (a • (x + s • v)) (b • (x + t • v))
  rwa [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb] at hh

end Kawasaki.Energy

